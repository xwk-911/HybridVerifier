"""Resource-aware admission and cross-process provider backpressure.

Only infrastructure failures reduce concurrency or permit bounded retries.
No symbolic state, proof result or model response is reused by this module.
"""
from contextlib import contextmanager
import errno
import fcntl
import json
import math
import os
from pathlib import Path
import re
import threading
import time
import uuid


def _number(path):
    try:
        value = Path(path).read_text().strip()
        return float(value) if value != 'max' else math.inf
    except (OSError, ValueError):
        return math.inf


def resources():
    """Use cgroup quotas inside containers, affinity and available host memory."""
    cpus = len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else os.cpu_count() or 1
    try:
        quota, period = Path('/sys/fs/cgroup/cpu.max').read_text().split()
        if quota != 'max': cpus = min(cpus, float(quota) / float(period))
    except (OSError, ValueError, ZeroDivisionError):
        pass
    available = math.inf
    try:
        for line in Path('/proc/meminfo').read_text().splitlines():
            if line.startswith('MemAvailable:'): available = int(line.split()[1]) * 1024
    except (OSError, ValueError):
        pass
    maximum = _number('/sys/fs/cgroup/memory.max')
    current = _number('/sys/fs/cgroup/memory.current')
    if math.isfinite(maximum) and math.isfinite(current):
        available = min(available, max(0, maximum - current))
    return {'cpus': max(.1, cpus), 'available_memory_bytes': available}


def automatic_capacity(count):
    resource = resources()
    # Updaters are largely I/O bound. Reserve memory for the native worker and
    # provider child, and keep a container-wide margin instead of spawning N
    # provider trees simply because a file defines N functions.
    memory = resource['available_memory_bytes']
    memory_slots = int(memory * .75 // (512 * 1024**2)) if math.isfinite(memory) else 64
    return max(1, min(count or 1, 64, math.ceil(resource['cpus'] * 2), max(1, memory_slots)))


def oom_kills():
    try:
        return int(dict(line.split() for line in Path('/sys/fs/cgroup/memory.events').read_text().splitlines())['oom_kill'])
    except (OSError, ValueError, KeyError):
        return 0


def transient_failure(code, text='', exception=None):
    if isinstance(exception, OSError) and exception.errno in {errno.ENOMEM, errno.EAGAIN}:
        return 'resource_pressure'
    text = text.lower()
    # An exhausted subscription/account is not a transient rate limit.
    if any(word in text for word in ['hit your usage limit', 'insufficient_quota', 'usage_limit_reached']):
        return None
    if re.search(r'\b(?:http|status|statuscode|status_code)[\"\x27]?\s*[:=]?\s*429\b', text) or any(
            word in text for word in ['too many requests', 'too_many_requests', 'rate_limit_exceeded',
                                     'rate limit exceeded', 'rate limit reached', 'ratelimiterror']):
        return 'provider_rate_limit'
    if any(word in text for word in ['cannot allocate memory', 'out of memory', 'resource temporarily unavailable',
                                     "can't start new thread", 'pthread_create failed']):
        return 'resource_pressure'
    if re.search(r'\b(?:http|status|statuscode|status_code)[\"\x27]?\s*[:=]?\s*(?:502|503|504)\b', text) or any(
            word in text for word in ['connection reset by peer', 'service temporarily unavailable']):
        return 'provider_unavailable'
    return None


@contextmanager
def state_file(path):
    path = Path(path)
    with path.with_suffix('.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        state = json.loads(path.read_text())
        before = json.dumps(state, sort_keys=True)
        yield state
        # Readers use the same lock: no partial JSON or lost concurrent update.
        if json.dumps(state, sort_keys=True) != before:
            temporary = path.with_name(path.name + '.tmp-' + uuid.uuid4().hex)
            temporary.write_text(json.dumps(state, indent=2) + '\n')
            temporary.replace(path)


def provider_limit(path, fallback):
    if not path: return fallback
    with state_file(path) as state:
        return max(1, min(fallback, state['updater_limit']))


def feedback(path, failure=None):
    if not path: return
    with state_file(path) as state:
        if failure:
            old = (state['function_limit'], state['updater_limit'])
            state['function_limit'] = max(1, state['function_limit'] // 2)
            state['updater_limit'] = max(1, state['updater_limit'] // 2)
            state['successes'] = 0
            state['last_reduction_monotonic'] = time.monotonic()
            state['events'].append({'reason': failure, 'monotonic': time.monotonic(),
                                    'before': old, 'after': [state['function_limit'], state['updater_limit']]})
        else:
            state['successes'] += 1
            if state['successes'] >= 4 and time.monotonic() - state['last_reduction_monotonic'] >= 5:
                state['function_limit'] = min(state['maximum'], state['function_limit'] + 1)
                state['updater_limit'] = min(state['updater_maximum'], state['updater_limit'] + 1)
                state['successes'] = 0


class AdaptiveAdmission:
    def __init__(self, path, count, updater_maximum=None):
        self.path = Path(path)
        self.maximum = automatic_capacity(count)
        self.active = 0
        self.condition = threading.Condition()
        self.path.write_text(json.dumps({'schema': 'qcp.adaptive-execution.v1',
            'maximum': self.maximum, 'function_limit': self.maximum,
            'updater_maximum': updater_maximum or self.maximum,
            'updater_limit': updater_maximum or self.maximum,
            'successes': 0, 'last_reduction_monotonic': 0, 'events': [],
            'initial_resources': {k: v if math.isfinite(v) else None for k, v in resources().items()}}))

    def acquire(self, stopped, deadline):
        with self.condition:
            while not stopped.is_set() and time.monotonic() < deadline:
                with state_file(self.path) as state:
                    # Do not kill in-flight work when a limit falls. New work
                    # and retries wait until the running set drains below it.
                    state['resource_limit'] = automatic_capacity(state['maximum'])
                    limit = min(state['function_limit'], state['resource_limit'])
                    if self.active < limit:
                        self.active += 1
                        state['peak_active_functions'] = max(state.get('peak_active_functions', 0), self.active)
                        return True
                self.condition.wait(.05)
        return False

    def release(self):
        with self.condition:
            self.active -= 1
            self.condition.notify_all()
