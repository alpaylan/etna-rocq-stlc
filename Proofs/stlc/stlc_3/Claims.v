(* etna-rocq-stlc shift_var_leq (Rust stlc_3). S = pstep; Sb = RE.stlc.gen.Sb_shift_var_leq,
   Sf = RE.stlc.gen.Sf; valid x = x closed and well-typed; P = SinglePreserve ∧ MultiPreserve
   (Spec.v, over Sb resp. Sf); b = Pred.member; alpha = type of the output. *)
From Coq Require Import List Arith Lia Bool ZArith.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.stlc.gen Require Import Base.
From RE.stlc.gen Require Sf SpecSf Sb_shift_var_leq SpecSb_shift_var_leq.
From RE.stlc Require Import StlcLib PredLib.
From RE.stlc.stlc_3 Require Import Pred.
Local Open Scope list_scope.
Module Sb := Sb_shift_var_leq.
Module SpecSb := SpecSb_shift_var_leq.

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

(* ---- Sb's contraction is the predicate's (no index ever clamps here) ---- *)
Definition go_b (d : Z) :=
  fix go (c: Z) (e: Expr) :=
        match e with
        | Var n =>
            if (Z.leb (Z.of_nat n) c) then Var n
            else Var (Z.to_nat (Z.of_nat n + d))
        | Bool b => Bool b
        | Abs t e => Abs t (go (1 + c)%Z e)
        | (App e1 e2) => App (go c e1) (go c e2)
        end.
Lemma sb_shift d e : Sb.shift d e = go_b d 0 e.
Proof. reflexivity. Qed.

Lemma go_b_corr d e : (-1 <= d)%Z -> forall k,
  toZ (go_b d (Z.of_nat k) e) = bshift_go (Z.of_nat k) d (toZ e).
Proof.
  intros Hd. induction e as [n|b|t e IH|e1 IH1 e2 IH2]; intros k.
  - simpl. destruct (Z.leb_spec (Z.of_nat n) (Z.of_nat k)); simpl; auto. f_equal. lia.
  - reflexivity.
  - change (go_b d (Z.of_nat k) (Abs t e)) with (Abs t (go_b d (1 + Z.of_nat k) e)).
    rewrite ZS. cbn [toZ bshift_go]. rewrite IH. do 2 f_equal. lia.
  - change (go_b d (Z.of_nat k) (App e1 e2)) with (App (go_b d (Z.of_nat k) e1) (go_b d (Z.of_nat k) e2)).
    cbn [toZ bshift_go]. rewrite IH1, IH2. reflexivity.
Qed.

Lemma shift_corr d e : (-1 <= d)%Z -> toZ (Sb.shift d e) = bshift d (toZ e).
Proof. intros Hd. rewrite sb_shift. apply (go_b_corr d e Hd 0). Qed.

Lemma subst_corr e : forall n s, toZ (Sb.subst n s e) = bsubst (Z.of_nat n) (toZ s) (toZ e).
Proof.
  induction e as [m|b|t e IH|e1 IH1 e2 IH2]; intros n s; simpl.
  - rewrite Zeqb_nat. destruct (Nat.eqb m n); reflexivity.
  - reflexivity.
  - rewrite IH, shift_corr by lia. do 2 f_equal. lia.
  - rewrite IH1, IH2. reflexivity.
Qed.

Lemma beta_corr s e : toZ (Sb.substTop s e) = beta (toZ s) (toZ e).
Proof.
  unfold Sb.substTop, beta, bsubst_top. rewrite shift_corr by lia.
  rewrite (subst_corr e 0), shift_corr by lia. reflexivity.
Qed.


(* ---- claims ---- *)

(* BUG SOUNDNESS (valid ∧ b ⇒ ¬P on Sb): holds when Sb's run reaches a normal form within
   MultiPreserve's fuel; refuted in general (bug_soundness_refuted below). *)
Theorem bug_soundness_fuel x : valid x -> member x = true -> Sb.multistep 40 Sb.pstep x <> None -> ~ P_sb x.
Proof.
  intros Hv Hm Hf [H1 H2]. rewrite sb_ms in Hf.
  destruct (sim_bug_fuel _ _ sb_is _ beta_corr x Hv Hm Hf) as [E|E].
  - apply H1. rewrite sb_single. exact E.
  - apply H2. rewrite sb_multi. exact E.
Qed.

(* REFINED FIX SOUNDNESS: ¬b ⇒ alpha(Sb x) = alpha(Sf x) *)
Theorem refined_fix_soundness x : valid x -> member x = false -> alpha (Sb.pstep x) = alpha (Sf.pstep x).
Proof. intros Hv Hm. exact (sim_refined _ _ sb_is _ beta_corr x Hv Hm). Qed.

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

(* MultiPreserve, refined claim over all its S calls: covered. *)
Theorem multi_covered x : valid x -> (forall y, In y (calls 40 Sb.pstep x) -> member y = false) ->
  SpecSb.prop_MultiPreserve x = Some true /\ SpecSf.prop_MultiPreserve x = Some true.
Proof.
  intros Hv H. split; [|apply sf_correct; auto].
  rewrite sb_multi. exact (refined_covers_multi _ _ refined_fix_soundness x Hv H).
Qed.

(* ... and already from ¬b at x alone (b includes MultiPreserve's own failure). *)
Theorem multi_outside_b x : valid x -> member x = false -> SpecSb.prop_MultiPreserve x = Some true.
Proof. intros Hv Hm. rewrite sb_multi. exact (sim_multi _ _ sb_is _ beta_corr x Hv Hm). Qed.

(* FIX CORRECTNESS: valid ∧ b ⇒ P on Sf (in fact on every valid input) *)
Theorem fix_correctness x : valid x -> member x = true ->
  SpecSf.prop_SinglePreserve x = Some true /\ SpecSf.prop_MultiPreserve x = Some true.
Proof. intros Hv _. apply sf_correct, Hv. Qed.

(* ---- witnesses (computed by vm_compute) ---- *)

(* BUG SOUNDNESS refuted: b holds (the Rust loop's 40th term is the ill-typed
   (Abs _ (Abs _ Omega))), but Sb's first step is correct and Sb never reaches a normal form, so
   Rocq's multistep runs out of fuel and MultiPreserve is vacuously true. *)
Definition w_bug : Expr :=
  (Abs (TFun TBool TBool) (App (App (App (Abs (TFun (TFun (TFun TBool TBool) TBool) (TFun (TFun TBool TBool) TBool)) (Var 0)) (Abs (TFun (TFun TBool TBool) TBool) (App (App (Abs (TFun (TFun (TFun TBool TBool) TBool) (TFun (TFun TBool TBool) TBool)) (Var 0)) (Abs (TFun (TFun TBool TBool) TBool) (Abs (TFun TBool TBool) (App (Var 1) (Var 0))))) (Var 0)))) (Abs (TFun TBool TBool) (Bool true))) (App (App (Abs (TFun (TFun TBool TBool) (TFun TBool TBool)) (Var 0)) (Abs (TFun TBool TBool) (Abs TBool (App (Var 1) (Var 0))))) (Var 0)))).

Theorem bug_soundness_refuted :
  valid w_bug /\ member w_bug = true /\ P_sb w_bug /\
  SpecSb.prop_SinglePreserve w_bug = Some true /\ SpecSb.prop_MultiPreserve w_bug = Some true /\
  Sb.multistep 40 Sb.pstep w_bug = None.
Proof. split; [eexists; vm_compute; reflexivity|]. unfold P_sb. vm_compute. repeat split; congruence. Qed.

(* With P = SinglePreserve only: refuted at a smaller input (b holds through MultiPreserve). *)
Definition w_single : Expr :=
  (Abs TBool (App (App (Abs TBool (Abs TBool (Abs (TFun TBool TBool) (Var 1)))) (Bool true)) (Var 0))).
Theorem bug_soundness_single_refuted :
  valid w_single /\ member w_single = true /\ SpecSb.prop_SinglePreserve w_single = Some true.
Proof. split; [eexists; vm_compute; reflexivity|]. vm_compute. split; reflexivity. Qed.

(* PLAIN FIX SOUNDNESS (¬b ⇒ Sb = Sf) refuted. *)
Definition w_fix : Expr := (Abs TBool (App (Abs TBool (Abs TBool (Var 1))) (Var 0))).
Theorem fix_soundness_refuted :
  valid w_fix /\ member w_fix = false /\ Sb.pstep w_fix <> Sf.pstep w_fix.
Proof. split; [eexists; vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. vm_compute. congruence. Qed.

(* MultiPreserve does not factor through alpha (S x) alone: same alpha, different verdicts. *)
Theorem multi_not_alpha_factor :
  valid w_single /\ alpha (Sb.pstep w_single) = alpha (Sf.pstep w_single) /\
  SpecSb.prop_MultiPreserve w_single = Some false /\ SpecSf.prop_MultiPreserve w_single = Some true.
Proof. split; [eexists; vm_compute; reflexivity|]. vm_compute. repeat split; reflexivity. Qed.

(* FOOTPRINT F = {valid x | Sb x <> Sf x}: r = ¬b is not exact in either direction. *)
Theorem footprint_F_minus_b : valid w_fix /\ member w_fix = false /\ Sb.pstep w_fix <> Sf.pstep w_fix.
Proof. exact fix_soundness_refuted. Qed.
Theorem footprint_b_minus_F : valid w_single /\ member w_single = true /\ Sb.pstep w_single = Sf.pstep w_single.
Proof. split; [eexists; vm_compute; reflexivity|]. vm_compute. split; reflexivity. Qed.
