#!/usr/bin/env python3
"""Build the bundled QCP libraries and the hybrid examples' shared lemmas."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=2)
    args = parser.parse_args()
    if not 1 <= args.jobs <= 64:
        parser.error('--jobs must be between 1 and 64')
    if 'version 8.20.1' not in subprocess.check_output(['coqc', '--version'], text=True):
        raise SystemExit('Coq 8.20.1 is required.')
    log = ROOT / '.build/libraries.log'
    log.parent.mkdir(exist_ok=True)
    (ROOT / 'out/formal').mkdir(parents=True, exist_ok=True)
    with log.open('w') as output:
        def run(command):
            output.write('$ ' + shlex.join(command) + '\n')
            output.flush()
            subprocess.run(command, cwd=ROOT, stdout=output, stderr=subprocess.STDOUT, check=True)
        for command in [
            ['make', '-C', 'Rocq/unifysl', 'depend'],
            ['make', '-C', 'Rocq/unifysl', '-j' + str(args.jobs)],
            ['make', '-C', 'Rocq', 'depend-core'],
            ['make', '-C', 'Rocq', '-j' + str(args.jobs), 'core'],
        ]:
            print(' '.join(command), flush=True)
            run(command)
        from check_coq import project_flags
        flags, _ = project_flags(ROOT / '_CoqProject')
        sources = sorted((ROOT / 'Rocq/examples/QCP_demos_LLM').glob('*.v'))
        order = subprocess.check_output(['coqdep', *flags, '-sort', *map(str, sources)],
                                        cwd=ROOT, text=True, stderr=output)
        selected = {source.resolve() for source in sources}
        for name in shlex.split(order):
            if Path(name).resolve() in selected:
                run(['coqc', *flags, name])
    print('Libraries built. Log: .build/libraries.log')


if __name__ == '__main__':
    try:
        main()
    except (OSError, subprocess.CalledProcessError) as exc:
        print('Library build failed; see .build/libraries.log. ' + str(exc), file=sys.stderr)
        raise SystemExit(1)
