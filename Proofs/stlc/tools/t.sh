#!/bin/sh
# dev loop: compile the given files (paths relative to stlc/) in order with the rocq-etna
# toolchain (../../tools/coqenv.sh), under the memory cap (../../tools/crun.py -> capped.py)
cd "$(dirname "$0")/.." || exit 1
python3 ../tools/crun.py --timeout 3000 -- sh ../tools/coqenv.sh sh -c 'for f in "$@"; do coqc -w -notation-incompatible-prefix -w -non-recursive -Q . RE.stlc "$f" || exit 1; done' sh "$@" 2>&1 | tail -${LINES_OUT:-40}
