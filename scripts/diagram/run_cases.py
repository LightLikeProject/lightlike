"""Run case_numbers.py on the registered cases, seeds and levels, a few processes at a time; one log per case and level.

    python3 -u scripts/diagram/run_cases.py WORDS LOGDIR [--jobs 6]

WORDS is the JSON file written by emit_lean.py.

Seeds: 18000 + 100 r + k, k the index of the case in CASES (the order registered in the rule). Standard library only.
Uses beyond QU2: a parallel driver for any table of generated-network checks.
"""
import os, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
CASES = ['013', '014', '015', '024', '025', '034', '0123', '0124', '0125', '0134', '0135', '0145', '0234', '0235',
         '1234', '01234', '01235', '01245']


def main():
    words, logdir = sys.argv[1], sys.argv[2]
    jobs = int(sys.argv[sys.argv.index('--jobs') + 1]) if '--jobs' in sys.argv else 6
    todo = [(k, sig, r) for r in (4, 5, 6) for k, sig in enumerate(CASES)]
    running = []
    while todo or running:
        while todo and len(running) < jobs:
            k, sig, r = todo.pop(0)
            log = os.path.join(logdir, 'c_%s_r%d.log' % (sig, r))
            cmd = [sys.executable, '-u', os.path.join(HERE, 'case_numbers.py'), sig, str(r), str(18000 + 100 * r + k),
                   '--words', words]
            running.append((subprocess.Popen(cmd, stdout=open(log, 'w'), stderr=subprocess.STDOUT), sig, r, log, time.time()))
            print('started', sig, r, time.strftime('%H:%M:%S'), flush=True)
        time.sleep(5)
        for item in list(running):
            p, sig, r, log, t0 = item
            if p.poll() is not None:
                last = open(log).read().strip().splitlines()[-1:]
                print('done', sig, r, '%.0fs' % (time.time() - t0), last[0][:160] if last else '', flush=True)
                running.remove(item)
            elif time.time() - os.path.getmtime(log) > 3600:
                p.kill()
                print('killed (silent 1 h)', sig, r, flush=True)
                running.remove(item)


if __name__ == '__main__':
    main()
