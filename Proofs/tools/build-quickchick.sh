#!/bin/sh
# Build QuickChick from alpaylan/QuickChick@programmable-pbt (commit 7f148351) and install it under
# ~/.cache/rocq-etna/qcpl-inst. Run inside the nixpkgs QuickChick build environment:
#   python3 tools/crun.py -- nix develop <pinned nixpkgs, see coqenv.sh>#coqPackages_8_20.QuickChick -c sh tools/build-quickchick.sh
set -e
W=$HOME/.cache/rocq-etna
mkdir -p $W/qcpl
if [ ! -d $W/qcpl/src ]; then
  gh api repos/alpaylan/QuickChick/tarball/7f148351b8946f067dfb06addaae24eb405f2309 > $W/qcpl/qcpl.tgz
  mkdir -p $W/qcpl/src && tar xzf $W/qcpl/qcpl.tgz -C $W/qcpl/src --strip-components=1
fi
cd $W/qcpl/src
# sequential @install: a parallel build races the plugin .cmxs (see coqenv.sh)
dune build -p coq-quickchick -j 2 @install || dune build -p coq-quickchick -j 2 @install
rm -rf $W/qcpl-inst; mkdir -p $W/qcpl-inst/lib/ocaml
dune install --prefix=$W/qcpl-inst --libdir $W/qcpl-inst/lib/ocaml coq-quickchick
