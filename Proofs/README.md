# Bug quantification proofs for this workload

This branch has native Rocq proofs, with no extraction, of the bug-quantification claims for all 10 mutants of this workload (`../Src`, at `afcfd54a`). For each mutant, every claim is proved or refuted with a concrete input:

| claim | statement |
|---|---|
| bug soundness | valid ∧ b ⇒ ¬P on Sb |
| fix soundness | ¬b ⇒ Sb = Sf, or refined with α = the type of the output |
| fix correctness | valid ∧ b ⇒ P on Sf |
| exact footprint | `footprint_sound` / `footprint_exact` (r ⇒ Sb = Sf, ¬r ⇒ Sb ≠ Sf) |

The predicates b are faithful translations of blind predicates written for the Rust STLC workload. There is no `Admitted` or `admit`, and `Print Assumptions` is "Closed under the global context" for all 123 theorems (`stlc/ASSUMPTIONS.txt`).

Details are in [`stlc/README.md`](stlc/README.md): setup, translation notes, per-mutant tables with theorem names, footprint counts and effort.

## The Rocq and Rust STLC workloads differ

The algorithm and the 10 mutations match, but two semantic differences change the results:

1. **Index clamping.** Indices here are `nat`, built with `Z.to_nat`. A would-be `Var(-1)` becomes `Var 0`, which is often well typed. The Rust workload keeps `Var(-1)`, which never type-checks. This affects `shift_var_all`, `shift_abs_no_incr` and `subst_var_none`. For the first two, **the `etna.toml` witness does not violate the property here**.
2. **`multistep` fuel.** `multistep 40` returns `None` when all 40 steps succeed, so MultiPreserve is then vacuously true. The Rust workload type-checks the 40th term instead. A mutant that produces a non-terminating term therefore passes MultiPreserve here.

As a result, bug soundness is refuted in Rocq for mutants 1–6 (by clamping for 2, 4 and 6; by fuel for 1, 3 and 5, with 26–29-node inputs). The same predicates are proved bug-sound against the Rust semantics, except mutant 6.

## Build

From `Proofs/stlc/`:

```
sh ../tools/coqenv.sh sh -c 'coq_makefile -f _CoqProject -o Makefile && make -j 2'
```

This uses Coq 8.20 from nixpkgs, ExtLib, and QuickChick from alpaylan/QuickChick@`7f148351`. (`stlc/tools/build.sh` does the same under a memory cap, through a helper that is not on this branch.)
