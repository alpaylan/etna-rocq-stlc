# rocq-etna/stlc: bug-quantification claims for the 10 ETNA STLC mutants, in Rocq

All claims are proved natively in Rocq on the ETNA Rocq workload. There is no extraction: the
Gallina of `etna-rocq-stlc` (commit `afcfd54a`, `~/.cache/ephyra-verus/repos/etna-rocq-stlc`) is
copied textually. The blind predicates are faithful Gallina translations of
`etna-stlc/stlc_N/check/src/pred.rs`, the Rust predicates written against the Rust workload.

Every main theorem is proved or refuted. There is no `Admitted`, `admit`, `Axiom` or `Parameter`.
`Print Assumptions` prints "Closed under the global context" for all 123 theorems listed in
`Assumptions.v`; the output is in `ASSUMPTIONS.txt`.

## Setup

The toolchain is the one `../tools/` set up for the BST/RBT proofs, reused unchanged:
- Coq 8.20.1, coq-ext-lib 0.13.2, from the nixpkgs build environment of
  `coqPackages_8_20.QuickChick` (nixpkgs 2786a2a7, pinned in `../tools/coqenv.sh`);
- QuickChick from alpaylan/QuickChick@programmable-pbt (7f148351), installed in
  `~/.cache/rocq-etna/qcpl-inst`. It provides `Derive Instance` and `-=>`, which this workload also
  needs.

No nix build was needed.

```
python3 -I tools/gen.py        # gen/: Base.v, Sf.v, Sb_<mutant>.v, SpecSf.v, SpecSb_<mutant>.v
sh tools/build.sh              # coq_makefile + make -j 2, via ../tools/crun.py (capped.py, 20 GB cap)
sh tools/t.sh FILE.v ...       # compile single files (same cap)
python3 -I tools/sim.py 10     # the empirical tables below (Python model of both workloads)
```

A full build from scratch takes about 1 min, with a peak of about 0.8 GB.

`tools/gen.py` reuses `../tools/gen.py`'s marauder resolver. `Base.v` holds the declarations Sb
and Sf share: everything in `Impl.v` before `Definition shift`, that is `Typ`, `Expr`, their
instances, `getTyp` and `typeCheck`. `Sb_<m>.v` / `Sf.v` hold the rest of `Impl.v` with mutant m
(resp. none) applied. `Spec*.v` is `Spec.v` verbatim, with only its import line changed.

## Layout

| file | content | lines |
|---|---|---|
| `StlcLib.v` | getTyp equations; **Sf type preservation** (`sf_preserve`, `sf_multistep_preserve`), proved once, generically; `sf_correct` (fix correctness); the abstract step interface `IsPstep`; `single_factor`, `multi_factor`, `refined_covers_multi`; the induction skeleton `step_keeps_typ` | 445 |
| `PredLib.v` | `ZExpr` (Rust's i32-indexed Expr), `toZ`, `lookup`/`typ_of`, the predicates' shared skeletons `zpstep`/`zsos`/`zloop`, `member_sim`; correspondence lemmas (`zpstep_toZ`, `zsos_toZ`); the generic SIM theorems (`sim_bug_fuel`, `sim_refined`, `sim_multi`, `retypes_single`, `not_retypes_alpha`) | 391 |
| `stlc_N/Pred.v` | the translated predicate (`member`) | 25-72 |
| `stlc_N/Claims.v` | the claims for mutant N | 85-278 |
| `Assumptions.v`, `ASSUMPTIONS.txt` | `Print Assumptions` for every claim theorem | |
| `tools/sim.py`, `tools/rnd.py`, `tools/w1.py`, `tools/w2.py` | Python model of both workloads (Rocq and Rust semantics) and the literal predicates. Used for the counts below and to find witnesses; every witness used in a proof is re-checked there by `vm_compute` | |

Total: 3040 lines of Rocq (836 shared, 2204 per mutant).

## Framing

- S = `pstep`. x = the property's argument e. valid x = e is closed and well-typed
  (`exists t, getTyp [] e = Some t`).
- P = SinglePreserve ∧ MultiPreserve, the etna.toml properties of Spec.v run on Sb. P holds means
  neither returns `Some false`; on valid inputs both return `Some _`.
- α(o) = `option_map (getTyp []) o`, the type of S's output. This is `alpha` in StlcLib.
- Claims:
  - bug soundness: valid ∧ b ⇒ ¬P on Sb;
  - plain fix soundness: ¬b ⇒ Sb x = Sf x;
  - refined fix soundness: valid ∧ ¬b ⇒ α(Sb x) = α(Sf x);
  - fix correctness: valid ∧ b ⇒ P on Sf;
  - footprint F = {valid x | Sb x ≠ Sf x}.
- No completeness claim.

## Rocq vs Rust: do the two workloads correspond?

The algorithms are the same: `getTyp`/`get_typ`, `shift` (a `go` with a cutoff), `subst`,
`substTop`/`subst_top`, `pstep` (parallel: steps under `Abs`; on `App (Abs _ e1) e2` steps both
sides, then contracts), `multistep`, and both properties. The 10 marauder blocks are the same
mutations at the same places, with the same names. Three representation differences matter:

1. **Indices: nat + `Z.to_nat` vs i32.** Rocq's `shift` computes `Var (Z.to_nat (Z.of_nat n + d))`.
   A would-be index -1 is clamped to `Var 0`, while Rust builds `Var(-1)`, which `get_typ`
   rejects (`if *i < 0 { None }`). Neither workload ever goes negative on a positive shift.
   - Sf never produces -1, on any term. The down-shift follows a substitution that removed every
     occurrence of the cutoff variable (`fgo_strengthen` / `sf_subst_noocc`).
   - Seven mutants never clamp either. The proofs are `beta_corr` in each `Claims.v`, which
     says Sb's contraction equals the Rust predicate's on `toZ`:
     - shift_var_none and shift_var_leq: the shift never lowers an index to -1;
     - subst_var_all, subst_abs_no_shift, subst_abs_no_incr: the substituted term has no `Var 0`
       outside its binders (`top0` lemmas);
     - substTop_no_shift and substTop_no_shift_back: there is no down-shift at all.
   - Three mutants clamp: **shift_var_all, shift_abs_no_incr and subst_var_none.** On these Rust's
     `Var(-1)` is Rocq's `Var 0`, which is often typable. One consequence: the etna.toml witness
     of shift_var_all and shift_abs_no_incr, `(App (Abs TBool (Abs TBool (Var 0))) (Bool #t))`,
     does **not** violate P in Rocq. Sb gives `(Abs TBool (Var 0))`, the same term as Sf. This is
     proved in `stlc_2/4 bug_soundness_refuted`.
2. **multistep fuel.** Rocq's `multistep 40` returns `None` when all 40 calls step, and
   `mtypeCheck None _ = true`, so MultiPreserve is then vacuously true. Rust's `multistep` returns
   the 40th term and type-checks it. Proofs cover the Rocq semantics. The Rust predicates'
   `iterate_breaks` loop follows the Rust semantics and is translated literally.
3. Cosmetic: Rocq's `pstep` uses the option monad (`bind`) and `fromMaybe`, Rust uses `?` and
   `unwrap_or_else`. Rocq's `getTyp` on `App` looks at the argument's type only once the function
   type is a `TFun`; Rust computes both first. Both are pure, so the results are equal.

## Translation of the predicates

- The Rust `Expr` is translated as `ZExpr` (Var : Z). Rust's `i32` overflow cannot happen on these
  terms. The predicate sees a Rocq input x as `toZ x`. `Typ` is shared. `clone`/`copy_ctx` are
  the identity, `TCtx`/`Ctx` become `list Typ` and `push t c` becomes `t :: c`. `==`/`!=` on
  `Typ` / `Option<Typ>` become `tyeqb` / `otyeqb`, which are reflected.
- Functions that are textually identical across files are defined once in PredLib: `lookup`,
  `typ_of`, `same_typ`, `first_step_breaks`, `iterate_breaks`, `member` (as `member_sim`),
  `shift_from` (= stlc_5's `shift_go`) and the correct `subst` (stlc_9/10). So are the step
  skeletons, with each file's contraction as a parameter: `bstep` = `zpstep beta` (stlc_1..5)
  and `step_or_self` = `zsos beta` (stlc_7..10). Rust's inline `step_or_self` inside `bstep` is
  inlined in `zpstep`.
- `iterate_breaks`'s `while k < 40 { ... None => k = 40 ... }` becomes `zloop beta 40`: up to 40
  steps, stopping at a term with no step. This keeps the Rust fuel semantics (point 2 above).
- `generate` is not translated, because no claim uses it.
- Kinds of predicate, as the task described them:
  - stlc_1..5 **simulate the buggy code**: b = "typed ∧ (the simulated first step changes the type
    ∨ the simulated 40-step run does)". For 1/3/5 the simulation is exactly Sb (`beta_corr`).
  - stlc_6 is **structural** (`hits`/`bad_occ` on the unstepped term).
  - stlc_7..10 are **hybrid**: `hits` (structural) ∧ `step_retypes` (simulated step changes the
    type).

## Results

Theorem names are in `stlc_N/Claims.v`, namespace `RE.stlc.stlc_N.Claims`.

- P-sound: bug soundness for P = Single ∧ Multi.
- S-sound: bug soundness for SinglePreserve alone.
- plain FS: plain fix soundness (¬b ⇒ Sb = Sf).
- refined FS: refined fix soundness (α).
- Multi (x): ¬b at x ⇒ MultiPreserve on Sb.
- Multi (calls): every S call of the Sb run is ¬b ⇒ MultiPreserve on Sb (= Sf).
- FC: fix correctness.

**Bug soundness**

| N | mutant | P-sound | S-sound |
|---|---|---|---|
| 1 | shift_var_none | **refuted** `bug_soundness_refuted` (fuel, below); **proved** when Sb's run ends within the fuel: `bug_soundness_fuel` | refuted `bug_soundness_single_refuted` |
| 2 | shift_var_all | **refuted** `bug_soundness_refuted` (etna witness; clamp) | refuted (same) |
| 3 | shift_var_leq | refuted (fuel), proved with fuel side condition (as 1) | refuted |
| 4 | shift_abs_no_incr | refuted (etna witness; clamp) | refuted |
| 5 | subst_var_all | refuted (fuel), proved with fuel side condition (as 1) | refuted |
| 6 | subst_var_none | refuted `bug_soundness_refuted` (clamp) | refuted |
| 7 | subst_abs_no_shift | **proved** `bug_soundness` | **proved** `bug_soundness_single` |
| 8 | subst_abs_no_incr | proved | proved |
| 9 | substTop_no_shift | proved | proved |
| 10 | substTop_no_shift_back | proved | proved |

**Fix soundness and MultiPreserve**

| N | plain FS | refined FS | Multi (x) | Multi (calls) |
|---|---|---|---|---|
| 1 | refuted `fix_soundness_refuted` | **proved** `refined_fix_soundness` | proved `multi_outside_b` | proved `multi_covered` |
| 2 | refuted | **refuted** `refined_fix_soundness_refuted` | refuted | **refuted** `multi_covered_refuted` |
| 3 | refuted | proved | proved | proved |
| 4 | refuted | **proved** (relation proof) | *open* (0 counterexamples in 98574 + 40000 inputs) | proved |
| 5 | refuted | proved | proved | proved |
| 6 | refuted | **proved** (structural) | refuted `multi_outside_b_refuted` | proved |
| 7 | refuted | proved (structural) | refuted | proved |
| 8 | refuted | proved (structural) | refuted | proved |
| 9 | refuted | proved (structural) | refuted | proved |
| 10 | refuted | proved (structural) | refuted | proved |

**Fix correctness: proved for every mutant**, as `fix_correctness`. The proof is generic: valid
⇒ P on Sf (`StlcLib.sf_correct`, from `sf_preserve` and `sf_multistep_preserve`).

**Factoring through α** (every N):
- `single_factors`: SinglePreserve = P1 ∘ (mt x, α(S x)), on Sb and on Sf, with one fixed P1.
- MultiPreserve does **not** factor through α(S x). `multi_not_alpha_factor` gives a valid x with
  α(Sb x) = α(Sf x), but MultiPreserve is `Some false` on Sb and `Some true` on Sf.
- `multi_factors`: MultiPreserve = Q ∘ (alphas of all its S calls): `Some (Q true t (atrace 40 S x))`.
- `refined_covers_multi` (generic): refined FS at every S call of the Sb run implies MultiPreserve
  on Sb. This is the proof of every "Multi (calls)" entry.

What the refutations rest on:

- **Fuel (1, 3, 5).** The witnesses (`w_bug`) are hand-built (`tools/w1.py`, `tools/w2.py`, 26
  and 29 nodes). Step 1 contracts only identity redexes, so it is correct and well-typed. Step 2
  fires a variable capture that creates `λw. w w` twice and applies one to the other: Ω. So Sb
  never reaches a normal form. `Sb.multistep 40 = None` makes Rocq's MultiPreserve vacuously
  true. The Rust loop type-checks the 40th term, `Abs _ (Abs _ Ω)`, so b holds.
  - w1 refutes 1 and 5; w2 refutes 1 and 3.
  - No input of size ≤ 10 runs out of fuel; random search found none either.
  - `bug_soundness_fuel` proves the claim under the side condition `Sb.multistep 40 Sb.pstep x <>
    None`. So the fuel gap is the only gap.
- **Clamp (2, 4, 6).** Bug soundness fails on 9545 / 9558 / 3003 of the 98574 inputs with ≤ 10
  nodes. Refined FS for 2: Rust's -1 comes back as 0 under shift_var_all's +1 shift, while Rocq's
  clamped 0 becomes 1. The witness `w_alpha` has 9 nodes; 13 such inputs exist up to size 10.
  For 4 the same divergence is harmless. That is the relation proof: R relates Rust terms to Rocq
  terms equal "except that a negative Rust index stands for any Rocq term". One Sb step preserves
  "R, or the Rust term contains a negative index", and a typable Rust term contains none.
- **Plain FS** is refuted for every mutant. The bug often yields a different but equally typed
  term, e.g. stlc_1's `w_fix`, where Sb gives `Var 1` and Sf gives `Var 0` under the same binders.

### Structural refined proofs (6..10, 4)

Each proof shows that if `hits` is false, the buggy step keeps the type. The shared induction
skeleton is `StlcLib.step_keeps_typ`; each mutant proves the redex case.

| N | redex-case lemma | content |
|---|---|---|
| 9 | `subst_typ` | an outer variable keeps its index but is read one binder out |
| 10 | `shift_typ`, `subst_typ` | the argument's free variables are read one binder out, and so are outer variables |
| 8 | `subst_typ` | the binder becomes the outermost body binder; `Var 0` under k ≥ 1 binders is replaced |
| 7 | `arg_typ` (with `arg_bad_k0`), `subst_typ` | the unlifted argument is under the final down-shift |
| 6 | `down_typ`, `OG_down`, `bad_occ_OG` | a size induction relating `bad_occ` on the unstepped body to `OG` on the stepped body; it accounts for inner contractions that drop arguments and shift down |

In every case the Rust conditions were exactly what the proof needed. No predicate had to change.

## Footprint

F is exact in neither direction for r = ¬b:
- F ∖ b is nonempty for every mutant (`footprint_F_minus_b`, the plain-FS witness).
- b ∖ F is nonempty for 1..6 (`footprint_b_minus_F`): there the bug shows only in a later
  MultiPreserve call (1, 3, 5), or Rocq's clamp makes Sb agree with Sf (2, 4, 6).
- b ⊆ F is proved for 7..10 (`footprint_b_in_F`).

No structural exact r was derived. Proving one needs an injectivity analysis of the parallel step:
different inner results can still give the same output when an argument is dropped. Counts on
all 98574 closed well-typed terms with ≤ 10 nodes and annotations in {TBool, TBool→TBool}
(`tools/sim.py 10`, Rocq semantics, literal predicates):

| N | \|b\| | \|F\| | \|F∖b\| | \|b∖F\| | b ∧ P (bug-unsound) | b ∧ Single ok | ¬b ∧ α differs | ¬b ∧ Multi fails |
|---|---|---|---|---|---|---|---|---|
| 1 | 26225 | 36591 | 10507 | 141 | 0 | 465 | 0 | 0 |
| 2 | 14833 | 10348 | 4602 | 9087 | 9545 | 9595 | 13 | 13 |
| 3 | 985 | 1879 | 938 | 44 | 0 | 44 | 0 | 0 |
| 4 | 14859 | 10348 | 4576 | 9087 | 9558 | 9608 | 0 | 0 |
| 5 | 25466 | 45364 | 20219 | 321 | 0 | 468 | 0 | 0 |
| 6 | 11424 | 15422 | 4833 | 835 | 3003 | 3019 | 0 | 926 |
| 7 | 1840 | 3639 | 1799 | 0 | 0 | 0 | 0 | 73 |
| 8 | 9605 | 18722 | 9117 | 0 | 0 | 0 | 0 | 381 |
| 9 | 24522 | 33934 | 9412 | 0 | 0 | 0 | 0 | 716 |
| 10 | 28436 | 38951 | 10515 | 0 | 0 | 0 | 0 | 743 |

Further checks:
- A further 120000 random closed well-typed terms of size 5..30, over 5 annotation types
  (`tools/rnd.py`), gave 0 refined-FS counterexamples for 4 and 6..10.
- 40000 random terms gave 0 "Multi (x)" counterexamples for 4.
- At size ≤ 10, fuel is never exhausted. The fuel refutations of 1/3/5 need the hand-built inputs.

## Effort, and the Lean effort

- **Rocq.** 3040 lines: shared 836 (Sf preservation 170, the SIM framework 150) and 85..278 per
  mutant. The structural refined proofs are the longest: stlc_4 about 200 lines, stlc_6 about
  160, stlc_7 about 125.
- **Lean (parallel effort).** It works on the Rust code through Aeneas, so it uses Rust
  semantics: i32 indices and a 40th-term multistep. At the time of writing (`../../lean/stlc*`):
  - shared `Spike/Proofs/Stlc/*.lean`: 1291 lines;
  - per-mutant directories exist only for stlc_1 (1086 lines, including the extracted Sb), stlc_6
    (685) and stlc_8 (897).
  - Its measurement for stlc_1 (`lean/stlc_1/measure/out_1.txt`) agrees with the numbers above
    on the shared population: notb_alpha_diff = 0, b_minus_f = 141.
- **The two efforts are not proving the same statements on 1..6.** The fuel and clamp refutations
  above are Rocq-specific. Under the Rust semantics, the fuel gap does not exist and Var(-1) is
  untypable, so bug soundness is expected to hold there for the simulating predicates.
