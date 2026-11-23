#!/usr/bin/env python3
"""Provider-neutral synchronous bridge from native events to updater adapters."""
from __future__ import annotations

import json
import math
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time

from hybrid_update_protocol import (
    UPDATE_DELTA_SCHEMA, native_request, nl_slot_count,
    response_for, validate_response,
)
from hybrid_updater_config import manifest, resolve_config
from hybrid_updater_batches import adapter_input, plan_batches
from hybrid_nl_log import emit
from adaptive_execution import feedback, oom_kills, transient_failure


def stop(child):
    if child is None or child.poll() is not None:
        return
    try:
        os.killpg(child.pid, signal.SIGTERM)
    except ProcessLookupError:
        child.wait()
        return
    try:
        child.wait(timeout=1)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        child.wait()


def invoke_adapter(config, wire, env, dest, row, answer_required, *, deadline=None):
    """At most three infrastructure attempts within ONE updater deadline."""
    deadline = min(time.monotonic() + config['timeout_seconds'],
                   float(env.get('QCP_EXECUTION_DEADLINE', 'inf')),
                   deadline if deadline is not None else float('inf'))
    attempts = row.setdefault('attempts', [])
    for number in range(3):
        if time.monotonic() >= deadline:
            raise TimeoutError('Updater shared request/invocation budget exhausted')
        directory = dest if number == 0 else dest / 'attempts' / f'attempt-{number+1:04d}'
        directory.mkdir(parents=True, exist_ok=True)
        command = [word.replace('{schema_file}', str(dest/'schema.json')).replace(
            '{response_file}', str(directory/'answer.json')) for word in config['command']]
        row['argv'] = command
        local_env = {**env, 'QCP_UPDATER_REQUEST_DIR': str(directory)}
        attempt = {'index': number+1, 'started_monotonic': time.monotonic(),
                   'output_directory': str(directory), 'returncode': None}
        attempts.append(attempt)
        child = None
        failure = None
        initial_oom_kills = oom_kills()
        try:
            with tempfile.TemporaryDirectory(prefix='qcp-updater-') as isolated_cwd, \
                    (directory/'stdout.json').open('wb') as out, (directory/'stderr.log').open('wb') as err:
                row.setdefault('adapter_started_monotonic', time.monotonic())
                child = subprocess.Popen(command, env=local_env,
                    cwd=isolated_cwd if config['transport'] == 'prompt-stdio' else None,
                    stdin=subprocess.PIPE, stdout=out, stderr=err, start_new_session=True)
                child.communicate(wire, timeout=max(.001, deadline-time.monotonic()))
            attempt['returncode'] = child.returncode
            answer = directory/'answer.json' if answer_required else directory/'stdout.json'
            if child.returncode == 0 and answer.is_file():
                feedback(env.get('QCP_ADAPTIVE_STATE'))
                return answer
            text = '\n'.join((directory/name).read_text(errors='replace')[-16384:]
                             for name in ['stdout.json', 'stderr.log'])
            failure = transient_failure(child.returncode, text)
            if child.returncode in {-9, 137} and oom_kills() > initial_oom_kills:
                failure = 'resource_pressure'
            if not failure:
                raise RuntimeError('Updater adapter returned '+str(child.returncode)+
                                   (' without its response file' if not answer.is_file() else ''))
        except OSError as exc:
            failure = transient_failure(1, exception=exc)
            if not failure: raise
            attempt['error'] = str(exc)
        finally:
            stop(child)
            attempt['finished_monotonic'] = time.monotonic()
            attempt['infrastructure_failure'] = failure
            row['adapter_finished_monotonic'] = time.monotonic()
            row['returncode'] = attempt['returncode']
        feedback(env.get('QCP_ADAPTIVE_STATE'), failure)
        row['infrastructure_failure'] = failure
        if number == 2:
            raise RuntimeError('Updater infrastructure retries exhausted: '+failure)
        delay = min(.25 * 2**number, max(0, deadline-time.monotonic()))
        time.sleep(delay)
    raise RuntimeError('Updater did not complete')


def dispatch_request(config, request, env, dest, row, deadline, *, checkpoint=None, parent=None,
                     branch_review=False):
    """Run and validate one transport request under the original deadline."""
    if checkpoint is not None:
        parent = request if parent is None else parent
        cached, key = checkpoint.load(request, parent)
        row['checkpoint'] = {'status': 'hit' if cached is not None else 'miss',
                             'key': key, 'adapter_executed': False}
        if cached is not None:
            if time.monotonic() >= deadline:
                raise TimeoutError('Updater shared request/invocation budget exhausted')
            row['returncode'] = 0
            return cached
    text = adapter_input(request, config['transport'], branch_review=branch_review)
    row['input_chars'] = len(text)
    if len(text) > config['max_input_chars']:
        raise ValueError('Updater input exceeds max_input_chars before adapter dispatch')
    wire = text.encode('utf-8') if config['transport'] != 'legacy-env' else b''
    answer_required = False
    if config['transport'] == 'prompt-stdio':
        (dest/'prompt.txt').write_text(text)
        if request['schema'] == 'qcp.updater-boundary-request.v1':
            from hybrid_boundary_protocol import output_schema
            schema = output_schema(request, branch_review=branch_review)
        else:
            schema = json.loads(json.dumps(UPDATE_DELTA_SCHEMA))
            count = nl_slot_count(request['payload']['prompt'])
            schema['properties']['updates']['maxItems'] = count
            schema['properties']['updates']['items']['properties']['slot']['maximum'] = max(1, count)
        (dest/'schema.json').write_text(json.dumps(schema))
        answer_required = any('{response_file}' in word for word in config['command'])
    try:
        answer = invoke_adapter(config, wire, env, dest, row, answer_required, deadline=deadline)
    finally:
        if checkpoint is not None:
            row['checkpoint']['adapter_executed'] = 'adapter_started_monotonic' in row
    response = json.loads(answer.read_text())
    reviews = []
    if branch_review:
        from hybrid_boundary_protocol import separate_branch_reviews
        response, reviews = separate_branch_reviews(response, request)
    if config['transport'] != 'json-stdio':
        response = response_for(request, response)
    patch = validate_response(request, response)
    if branch_review:
        (dest/'branch-review.json').write_text(json.dumps({
            'schema': 'qcp.updater-branch-review.v1',
            'request_id': request['request_id'], 'input_sha256': request['input_sha256'],
            'boundary': request['payload']['boundary'], 'reviews': reviews,
            'requested_paths': len(request['payload']['paths']),
        }, ensure_ascii=False, indent=2))
    if checkpoint is not None:
        checkpoint.store(request, parent, patch)
        row['checkpoint'].update(status='stored', adapter_executed=True)
    return patch


def branch_review_enabled(config, request):
    if config['transport'] != 'prompt-stdio' or request['schema'] != 'qcp.updater-boundary-request.v1':
        return False
    flag = config.get('env', {}).get('QCP_UPDATER_BRANCH_REVIEW')
    return flag == '1' or (flag != '0' and any(
        p['payload'].get('allow_branch_closure') for p in request['payload']['paths']))


def dispatch_batches(config, request, env, dest, row, deadline):
    branch_review = branch_review_enabled(config, request)
    row['input_chars'] = len(adapter_input(request, config['transport'], branch_review=branch_review))
    if branch_review:
        row['branch_review'] = True
    row['max_input_chars'] = config['max_input_chars']
    checkpoint = None
    if config.get('checkpoint'):
        from hybrid_updater_checkpoint import UpdaterCheckpoint
        checkpoint = UpdaterCheckpoint(config)
        cached, key = checkpoint.load(request, request)
        row['checkpoint'] = {'status': 'hit' if cached is not None else 'miss',
                             'key': key, 'adapter_executed': False,
                             'scope': 'validated updater replies; native state is re-executed'}
        if cached is not None:
            if time.monotonic() >= deadline:
                raise TimeoutError('Updater shared request/invocation budget exhausted')
            row.update(batch_count=0, returncode=0)
            return cached
    batches = plan_batches(request, config['transport'], config['max_input_chars'],
                           branch_review=branch_review)
    row['batch_count'] = len(batches)
    if len(batches) == 1:
        return dispatch_request(config, request, env, dest, row, deadline,
                                checkpoint=checkpoint, parent=request, branch_review=branch_review)
    row['batches'] = []
    replies = []
    for index, batch in enumerate(batches, 1):
        directory = dest/'batches'/f'batch-{index:04d}'
        directory.mkdir(parents=True)
        (directory/'request.json').write_text(json.dumps(batch, ensure_ascii=False, indent=2))
        receipt = {'index': index, 'status': 'started', 'request_id': batch['request_id'],
                   'input_sha256': batch['input_sha256'],
                   'path_ids': [p['payload']['path_id'] for p in batch['payload']['paths']],
                   'directory': str(directory)}
        row['batches'].append(receipt)
        (directory/'run.json').write_text(json.dumps(receipt, ensure_ascii=False, indent=2))
        try:
            patch = dispatch_request(config, batch, env, directory, receipt, deadline,
                                     checkpoint=checkpoint, parent=request, branch_review=branch_review)
            response = response_for(batch, patch)
            (directory/'response.json').write_text(json.dumps(response, ensure_ascii=False, indent=2))
            replies.extend(patch['paths'])
            receipt['status'] = 'completed'
        except Exception as exc:
            receipt.update(status='error', error=str(exc))
            raise
        finally:
            row['returncode'] = receipt.get('returncode')
            if 'adapter_started_monotonic' in receipt:
                row.setdefault('adapter_started_monotonic', receipt['adapter_started_monotonic'])
            if 'adapter_finished_monotonic' in receipt:
                row['adapter_finished_monotonic'] = receipt['adapter_finished_monotonic']
            if checkpoint is not None:
                row['checkpoint']['adapter_executed'] = 'adapter_started_monotonic' in row
            row.setdefault('attempts', []).extend(
                {**attempt, 'batch_index': index} for attempt in receipt.get('attempts', []))
            (directory/'run.json').write_text(json.dumps(receipt, ensure_ascii=False, indent=2))
    # Rebind to the complete original request only after every batch validates.
    patch = validate_response(request, response_for(request, {'paths': replies}))
    if checkpoint is not None:
        checkpoint.store(request, request, patch)
        row['checkpoint'].update(status='stored', adapter_executed='adapter_started_monotonic' in row)
    return patch


def main():
    config = resolve_config(os.environ.get('QCP_UPDATER_CONFIG'))
    request = native_request(os.environ)
    boundary = request['schema'] == 'qcp.updater-boundary-request.v1'
    records = Path(os.environ['QCP_UPDATER_RECORDS']) if os.environ.get('QCP_UPDATER_RECORDS') else Path(
        tempfile.mkdtemp(prefix='qcp-updater-records-'))
    records.mkdir(parents=True, exist_ok=True)
    dest = Path(tempfile.mkdtemp(prefix='request-', dir=records))
    (dest/'request.json').write_text(json.dumps(request, ensure_ascii=False, indent=2))
    row = {'status': 'started', 'adapter': manifest(config)}
    try:queue_wait=float(os.environ.get('QCP_UPDATER_QUEUE_WAIT_SECONDS','0'))
    except ValueError:queue_wait=None
    row['queue_wait_seconds']=queue_wait if queue_wait is not None and math.isfinite(queue_wait) and queue_wait>=0 else None
    if 'task_id' in request['payload']:row['task_id']=request['payload']['task_id']
    (dest/'run.json').write_text(json.dumps(row, indent=2))
    env = os.environ.copy()
    env.update(config['env'])
    for key in ['QCP_EXECUTION_DEADLINE', 'QCP_ADAPTIVE_STATE']:
        if key in os.environ: env[key] = os.environ[key]
    env['QCP_UPDATER_REQUEST_DIR'] = str(dest)
    child = None
    started = time.monotonic()
    deadline = min(started + config['timeout_seconds'],
                   float(env.get('QCP_EXECUTION_DEADLINE', 'inf')))

    def cancel(*_):
        raise InterruptedError('Updater request cancelled')

    signal.signal(signal.SIGTERM, cancel)
    try:
        expected=os.environ.get('QCP_UPDATER_CONFIG_SHA256')
        if expected is not None and row['adapter']['config_sha256']!=expected:
            raise ValueError('Resolved updater configuration differs from the bound configuration')
        memo=None;effective=request;semantic=None
        if boundary and os.environ.get('QCP_UPDATER_MEMO_CONTEXT'):
            row['memo'] = {'status': 'not_applicable', 'adapter_executed': True,
                           'reason': 'Boundary batches are not single-path transition memo entries'}
        if os.environ.get('QCP_UPDATER_MEMO_CONTEXT') and not boundary:
            from updater_memo import TransitionMemo
            memo=TransitionMemo(os.environ['QCP_UPDATER_MEMO_ROOT'],
                os.environ['QCP_UPDATER_MEMO_CONTEXT'],os.environ['QCP_UPDATER_MEMO_CONTEXT_SHA256'],
                config,env,Path.cwd())
            effective,semantic,cached,receipt=memo.load(request)
            row['memo']=receipt
            (dest/'effective-request.json').write_text(json.dumps(effective,ensure_ascii=False,indent=2))
            if cached is not None:
                row.update(status='completed',returncode=0)
                (dest/'response.json').write_text(json.dumps(cached,ensure_ascii=False,indent=2))
                print(json.dumps(cached['patch'],ensure_ascii=False))
                return 0
            env['QCP_HYBRID_NL_UPDATE_PROMPT']=effective['payload']['prompt']
            row['memo']['adapter_executed']=True
        emit(request['request_id'], 'update', 'start',
             adapter_input(effective, config['transport'],
                           branch_review=branch_review_enabled(config, effective))
             if config['transport'] == 'prompt-stdio'
             else effective['payload']['prompt'])
        patch = dispatch_batches(config, effective, env, dest, row, deadline)
        response = response_for(effective, patch)
        if memo is not None:
            row['memo'].update(adapter_executed=True,**memo.store(request,semantic,patch))
            # Only the prompt-only source context changed. Frozen PRE, actual
            # events, pending and slot meanings stayed in both bound requests.
            response=response_for(request,patch)
        (dest/'response.json').write_text(json.dumps(response, ensure_ascii=False, indent=2))
        row['status'] = 'completed'
        emit(request['request_id'], 'update', 'delta', json.dumps(patch, ensure_ascii=False))
        emit(request['request_id'], 'update', 'end', 'exit 0')
        print(json.dumps(patch, ensure_ascii=False))
        return 0
    except Exception as exc:
        row.update(status='error', error=str(exc))
        emit(request['request_id'], 'update', 'end', 'error: '+str(exc))
        print('Updater failed: '+str(exc), file=sys.stderr)
        return 1
    finally:
        stop(child)
        row['elapsed_seconds'] = time.monotonic()-started
        (dest/'run.json').write_text(json.dumps(row, ensure_ascii=False, indent=2))


if __name__ == '__main__':
    raise SystemExit(main())
