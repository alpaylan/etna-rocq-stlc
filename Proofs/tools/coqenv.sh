#!/bin/sh
# Run a command in the rocq-etna toolchain: the build environment of nixpkgs (2786a2a7, pinned)
# coqPackages_8_20.QuickChick (Coq 8.20.1, coq-ext-lib 0.13.2, mathcomp-boot, elpi, simple-io) plus
# QuickChick from alpaylan/QuickChick@programmable-pbt (7f148351, the branch etna-cli's Rocq image
# installs; it provides `Derive Instance` and `-=>`, which the RBT workload needs), built by
# tools/build-quickchick.sh into ~/.cache/rocq-etna/qcpl-inst. (Stock QuickChick 2.1.1 lacks both,
# and its nixpkgs derivation does not build on aarch64-darwin: QuickChick.v loads the plugin .cmxs
# before dune has produced it.)
QC=$HOME/.cache/rocq-etna/qcpl-inst/lib/ocaml
NIXPKGS="https://api.flakehub.com/f/pinned/DeterminateSystems/nixpkgs-weekly/0.1.1125864%2Brev-2786a2a72088ecf32aea5b3ec52099e6a7cff78f/01a2301e-d980-7b00-81e5-40ef3a25360a/source.tar.gz?narHash=sha256-f/VVvxf5RsQgWVhUtefoca5ktVg0DA2bnkMOcmSnozo="  # nixpkgs 2786a2a7 (pinned)
exec nix develop "$NIXPKGS#coqPackages_8_20.QuickChick" -c sh -c \
  "export COQPATH=\"\$COQPATH:$QC/coq/user-contrib\"; export OCAMLPATH=\"$QC:\$OCAMLPATH\"; exec \"\$@\"" sh "$@"
