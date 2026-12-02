#!/bin/sh
# dev loop for a scratch file outside the project (not a deliverable): scratch.sh file.v
cd "$(dirname "$0")/.." || exit 1
python3 tools/crun.py --timeout 1800 -- sh tools/coqenv.sh coqc -w -notation-incompatible-prefix -Q . RE "$1" 2>&1 | head -${LINES_OUT:-60}
