#!/bin/sh
# dev loop: compile the given files in order with the real toolchain, under the memory cap
cd "$(dirname "$0")/.." || exit 1
python3 tools/crun.py --timeout 1800 -- sh tools/coqenv.sh sh -c 'for f in "$@"; do coqc -w -notation-incompatible-prefix -w -non-recursive -Q . RE "$f" || exit 1; done' sh "$@" 2>&1 | head -${LINES_OUT:-40}
