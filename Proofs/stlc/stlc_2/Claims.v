(* etna-rocq-stlc shift_var_all (Rust stlc_2). S = pstep; Sb = RE.stlc.gen.Sb_shift_var_all,
   Sf = RE.stlc.gen.Sf; valid x = x closed and well-typed; P = SinglePreserve ∧ MultiPreserve
   (Spec.v, over Sb resp. Sf); b = Pred.member; alpha = type of the output. *)
From Coq Require Import List Arith Lia Bool ZArith.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.stlc.gen Require Import Base.
From RE.stlc.gen Require Sf SpecSf Sb_shift_var_all SpecSb_shift_var_all.
From RE.stlc Require Import StlcLib PredLib.
From RE.stlc.stlc_2 Require Import Pred.
Local Open Scope list_scope.
Module Sb := Sb_shift_var_all.
Module SpecSb := SpecSb_shift_var_all.

Definition P_sb (x : Expr) : Prop :=
  SpecSb.prop_SinglePreserve x <> Some false /\ SpecSb.prop_MultiPreserve x <> Some false.

Lemma sb_single x : SpecSb.prop_SinglePreserve x = single Sb.pstep x.
Proof. unfold SpecSb.prop_SinglePreserve, SpecSb.mt, single. simpl. destruct (getTyp [] x); reflexivity. Qed.
Lemma sb_multi x : SpecSb.prop_MultiPreserve x = multi (ms 40 Sb.pstep) x.
Proof. unfold SpecSb.prop_MultiPreserve, SpecSb.mt, multi. simpl. destruct (getTyp [] x); reflexivity. Qed.
Lemma sb_ms : Sb.multistep = ms.
Proof. reflexivity. Qed.
Lemma sb_is : IsPstep Sb.substTop Sb.pstep.
Proof. prove_is_pstep Sb.pstep. Qed.

(* ---- claims that need no correspondence with b ---- *)

(* SinglePreserve = P1 ∘ alpha, on Sb and on Sf *)
Theorem single_factors x :
  SpecSb.prop_SinglePreserve x = P1 (getTyp [] x) (alpha (Sb.pstep x)) /\
  SpecSf.prop_SinglePreserve x = P1 (getTyp [] x) (alpha (Sf.pstep x)).
Proof. rewrite sb_single, sf_single. split; apply single_factor. Qed.

(* MultiPreserve = Q ∘ (alphas of all its S calls), on Sb and on Sf *)
Theorem multi_factors x t : getTyp [] x = Some t ->
  SpecSb.prop_MultiPreserve x = Some (Q true t (atrace 40 Sb.pstep x)) /\
  SpecSf.prop_MultiPreserve x = Some (Q true t (atrace 40 Sf.pstep x)).
Proof. intros H. rewrite sb_multi, sf_multi, sf_ms. split; apply multi_factor; auto. Qed.

(* FIX CORRECTNESS: valid ∧ b ⇒ P on Sf (in fact on every valid input) *)
Theorem fix_correctness x : valid x -> member x = true ->
  SpecSf.prop_SinglePreserve x = Some true /\ SpecSf.prop_MultiPreserve x = Some true.
Proof. intros Hv _. apply sf_correct, Hv. Qed.

(* PLAIN FIX SOUNDNESS (¬b ⇒ Sb = Sf) refuted. *)
Definition w_fix : Expr := (App (Abs (TFun TBool TBool) (Abs TBool (Var 1))) (Abs TBool (Var 0))).
Theorem fix_soundness_refuted :
  valid w_fix /\ member w_fix = false /\ Sb.pstep w_fix <> Sf.pstep w_fix.
Proof. split; [eexists; vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. vm_compute. congruence. Qed.

(* MultiPreserve does not factor through alpha (S x) alone: same alpha, different verdicts. *)
Definition w_mna : Expr := (App (App (Abs TBool (Abs TBool (Abs TBool (Abs (TFun TBool TBool) (Var 2))))) (Bool true)) (Bool true)).
Theorem multi_not_alpha_factor :
  valid w_mna /\ alpha (Sb.pstep w_mna) = alpha (Sf.pstep w_mna) /\
  SpecSb.prop_MultiPreserve w_mna = Some false /\ SpecSf.prop_MultiPreserve w_mna = Some true.
Proof. split; [eexists; vm_compute; reflexivity|]. vm_compute. repeat split; reflexivity. Qed.

(* FOOTPRINT F = {valid x | Sb x <> Sf x}: r = ¬b is not exact (F ∖ b is nonempty). *)
Theorem footprint_F_minus_b : valid w_fix /\ member w_fix = false /\ Sb.pstep w_fix <> Sf.pstep w_fix.
Proof. exact fix_soundness_refuted. Qed.

(* BUG SOUNDNESS refuted (also for P = SinglePreserve alone), at the etna witness: the Rust
   step yields Var(-1) (untypable), Rocq's Z.to_nat clamps it to Var 0, which is typable. *)
Definition w_bug : Expr := (App (Abs TBool (Abs TBool (Var 0))) (Bool true)).
Theorem bug_soundness_refuted :
  valid w_bug /\ member w_bug = true /\ P_sb w_bug /\
  SpecSb.prop_SinglePreserve w_bug = Some true /\ SpecSb.prop_MultiPreserve w_bug = Some true.
Proof. split; [eexists; vm_compute; reflexivity|]. unfold P_sb. vm_compute. repeat split; congruence. Qed.

(* b ∖ F is nonempty too (same witness: Sb and Sf agree). *)
Theorem footprint_b_minus_F : valid w_bug /\ member w_bug = true /\ Sb.pstep w_bug = Sf.pstep w_bug.
Proof. split; [eexists; vm_compute; reflexivity|]. vm_compute. split; reflexivity. Qed.

(* REFINED FIX SOUNDNESS refuted (Rust's -1 comes back as 0 under the buggy +1 shift, Rocq's
   clamped 0 becomes 1). The same input refutes the MultiPreserve claims: every S call of the
   Sb run is outside b, yet MultiPreserve fails on Sb. *)
Definition w_alpha : Expr := (App (Abs (TFun TBool TBool) (Abs (TFun TBool TBool) (Var 1))) (App (Abs TBool (Abs TBool (Var 0))) (Bool true))).
Theorem refined_fix_soundness_refuted :
  valid w_alpha /\ member w_alpha = false /\ alpha (Sb.pstep w_alpha) <> alpha (Sf.pstep w_alpha).
Proof. split; [eexists; vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. vm_compute. congruence. Qed.
Theorem multi_covered_refuted :
  valid w_alpha /\ forallb (fun y => negb (member y)) (calls 40 Sb.pstep w_alpha) = true /\
  SpecSb.prop_MultiPreserve w_alpha = Some false /\ SpecSf.prop_MultiPreserve w_alpha = Some true.
Proof. split; [eexists; vm_compute; reflexivity|]. vm_compute. repeat split; reflexivity. Qed.
