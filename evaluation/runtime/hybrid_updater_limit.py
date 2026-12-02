#!/usr/bin/env python3
"""Per-run, cross-process updater semaphore (POSIX flock slots).

Exec preserves the acquired descriptor, so the permit covers the entire adapter
process lifetime and is automatically released on exit, failure, or termination.
"""
from __future__ import annotations

import fcntl
import os
from pathlib import Path
import sys
import time
from adaptive_execution import provider_limit


def main() -> int:
    directory = Path(os.environ["QCP_UPDATER_LIMIT_DIR"])
    count = int(os.environ["QCP_UPDATER_LIMIT_JOBS"])
    command = os.environ["QCP_UPDATER_ORIGINAL_CMD"]
    if count < 1 or not command:
        raise ValueError("positive slot count and updater command required")
    queued=time.monotonic()
    while True:
        if time.monotonic() >= float(os.environ.get('QCP_EXECUTION_DEADLINE', 'inf')):
            print('Updater queue exceeded the shared invocation budget', file=sys.stderr)
            return 124
        with (directory / '.admission.lock').open('a') as admission:
            fcntl.flock(admission, fcntl.LOCK_EX)
            limit = provider_limit(os.environ.get('QCP_ADAPTIVE_STATE'), count)
            busy, candidate = 0, None
            # Count all existing leases, including high-numbered slots held
            # before a reduction. Merely scanning range(new_limit) could admit
            # more work while those older provider processes are still alive.
            for index in range(count):
                fd = os.open(directory / str(index), os.O_RDWR | os.O_CREAT, 0o600)
                try:
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    busy += 1
                    os.close(fd)
                    continue
                if candidate is None: candidate = fd
                else: os.close(fd)
            if candidate is not None:
                if busy < limit:
                    os.set_inheritable(candidate, True)
                    env = os.environ.copy()
                    env['QCP_UPDATER_QUEUE_WAIT_SECONDS']=str(time.monotonic()-queued)
                    env["QCP_HYBRID_NL_UPDATE_CMD"] = command
                    # The admission lock is CLOEXEC; only the lifetime lease
                    # remains inherited by the actual adapter process.
                    os.execve("/bin/sh", ["sh", "-c", command], env)
                os.close(candidate)
        time.sleep(0.025)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(f"updater limiter failed: {exc}", file=sys.stderr)
        raise SystemExit(1)
