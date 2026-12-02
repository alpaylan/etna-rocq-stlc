#!/bin/sh
# Build everything in _CoqProject (incremental), in the rocq-etna toolchain, under the memory cap:
#   sh tools/build.sh [make targets]
cd "$(dirname "$0")/.." || exit 1
python3 ../tools/crun.py --timeout 3600 -- sh ../tools/coqenv.sh sh -c 'coq_makefile -f _CoqProject -o Makefile >/dev/null && make -j 2 "$@"' sh "$@" 2>&1 | grep -v '^COQ\|^make\|unpacking' | tail -${LINES_OUT:-30}
