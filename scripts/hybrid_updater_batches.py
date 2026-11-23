"""Size-bound transport batches without changing path requests or their facts."""
from __future__ import annotations

import json

from hybrid_update_protocol import UPDATE_SYSTEM_PROMPT, validate_request


BRANCH_REVIEW_PROMPT = (
    'For each path supply branch_review alongside patch. Use keep by default. '
    'Use candidate only if this recorded current path is impossible from existing premises. '
    'Identify its guard and cite exact path-local facts. '
    'Use conflict when NL contradicts the observed state. Cite NL separately from formal '
    'facts. Never assume the target assertion, optimistic observations, or your own patch. '
    'Where branch closure is available, candidate emits a proof obligation and stops this path. '
    'Otherwise the decision is recorded for review.'
)


def adapter_input(request, transport, *, branch_review=False):
    if transport == 'json-stdio':
        return json.dumps(request)
    prompt = request['payload']['prompt']
    if transport == 'prompt-stdio':
        system = UPDATE_SYSTEM_PROMPT
        if request['schema'] == 'qcp.updater-boundary-request.v1':
            from hybrid_boundary_protocol import SYSTEM_PROMPT
            system = SYSTEM_PROMPT
            if branch_review:
                system += '\n\n' + BRANCH_REVIEW_PROMPT
        return system + '\n\n' + prompt
    return prompt  # Historical legacy-env adapters read their native environment.


def plan_batches(request, transport, limit, *, branch_review=False):
    """Preflight every path before dispatch; never truncate an oversized path."""
    validate_request(request)
    def input_size(part):
        return len(adapter_input(part, transport, branch_review=branch_review))

    if input_size(request) <= limit:
        return [request]
    if request['schema'] != 'qcp.updater-boundary-request.v1' or transport == 'legacy-env':
        raise ValueError(f'Updater input exceeds max_input_chars={limit}; '
                         'a single path cannot be split safely')
    from hybrid_boundary_protocol import boundary_request
    where = request['payload']['boundary']
    batches, current = [], None
    for path in request['payload']['paths']:
        single = boundary_request(where, [path])
        size = input_size(single)
        if size > limit:
            raise ValueError(f'Updater path {path["payload"]["path_id"]} needs {size} '
                             f'input characters, exceeding max_input_chars={limit}; '
                             'no paths dispatched and no facts truncated')
        if current is None:
            current = single
            continue
        candidate = boundary_request(where, [*current['payload']['paths'], path])
        if input_size(candidate) <= limit:
            current = candidate
        else:
            batches.append(current)
            current = single
    batches.append(current)
    return batches
