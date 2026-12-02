#!/usr/bin/env python3
"""Run one command under aeneas-testing/capped.py (20 GB cap, own process group, <= 3 heavy
commands machine-wide, pauses while swap > 20 GB).

  python3 tools/crun.py [--timeout S] -- cmd args...
"""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(HERE)), "aeneas-testing"))
import capped  # noqa: E402

args = sys.argv[1:]
timeout = 3600
if args and args[0] == "--timeout":
    timeout = int(args[1])
    args = args[2:]
if args and args[0] == "--":
    args = args[1:]
rc, out, stats = capped.run(args, timeout=timeout)
sys.stdout.write(out)
print(f"[crun] rc={rc} {stats}", file=sys.stderr)
sys.exit(rc if isinstance(rc, int) else 99)
