#!/bin/sh
# Build everything listed in _CoqProject (inside the toolchain env, under the memory cap):
#   python3 tools/crun.py -- sh tools/coqenv.sh sh tools/build.sh
cd "$(dirname "$0")/.." || exit 1
coq_makefile -f _CoqProject -o Makefile >/dev/null && make -j 2 "$@"
