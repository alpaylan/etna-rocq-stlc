(* etna-rocq-stlc substTop_no_shift_back (Rust stlc_10). S = pstep; Sb = RE.stlc.gen.Sb_substTop_no_shift_back,
   Sf = RE.stlc.gen.Sf; valid x = x closed and well-typed; P = SinglePreserve ∧ MultiPreserve
   (Spec.v, over Sb resp. Sf); b = Pred.member; alpha = type of the output. *)
From Coq Require Import List Arith Lia Bool ZArith.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.stlc.gen Require Import Base.
From RE.stlc.gen Require Sf SpecSf Sb_substTop_no_shift_back SpecSb_substTop_no_shift_back.
From RE.stlc Require Import StlcLib PredLib.
From RE.stlc.stlc_10 Require Import Pred.
Local Open Scope list_scope.
Module Sb := Sb_substTop_no_shift_back.
Module SpecSb := SpecSb_substTop_no_shift_back.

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

(* ---- Sb's contraction is the predicate's (Sb never shifts down here) ---- *)
Lemma sb_shift d e : Sb.shift d e = fgo d 0 e.
Proof. reflexivity. Qed.

Lemma subst_corr e : forall n s, toZ (Sb.subst n s e) = zsubst (Z.of_nat n) (toZ s) (toZ e).
Proof.
  induction e as [m|b|t e IH|e1 IH1 e2 IH2]; intros n s; simpl.
  - rewrite Zeqb_nat. destruct (Nat.eqb m n); reflexivity.
  - reflexivity.
  - rewrite IH, sb_shift, fgo_toZ_up0. do 2 f_equal. lia.
  - rewrite IH1, IH2. reflexivity.
Qed.

Lemma beta_corr s e : toZ (Sb.substTop s e) = beta (toZ s) (toZ e).
Proof. unfold Sb.substTop, beta. rewrite (subst_corr e 0), sb_shift, fgo_toZ_up0. reflexivity. Qed.

(* ---- claims ---- *)

(* BUG SOUNDNESS: valid ∧ b ⇒ ¬P on Sb; in fact SinglePreserve already fails (step_retypes). *)
Theorem bug_soundness_single x : valid x -> member x = true -> SpecSb.prop_SinglePreserve x = Some false.
Proof.
  intros Hv Hm. unfold member in Hm. apply andb_true_iff in Hm as [_ Hm].
  rewrite sb_single. exact (retypes_single _ _ sb_is _ beta_corr x Hv Hm).
Qed.

Theorem bug_soundness x : valid x -> member x = true -> ~ P_sb x.
Proof. intros Hv Hm [H _]. apply H, bug_soundness_single; auto. Qed.

(* FOOTPRINT: b ⊆ F (the fix changes the output of every bug input). *)
Theorem footprint_b_in_F x : valid x -> member x = true -> Sb.pstep x <> Sf.pstep x.
Proof.
  intros Hv Hm E. pose proof (bug_soundness_single x Hv Hm) as H1.
  pose proof (proj1 (sf_correct x Hv)) as H2. rewrite sf_single in H2. rewrite sb_single in H1.
  unfold single in H1, H2. rewrite E in H1. congruence.
Qed.

(* MultiPreserve: ¬b at x alone does not give it on Sb (the bug can first hit a later call). *)
Definition w_mcf : Expr := (Abs TBool (App (App (Abs (TFun TBool TBool) (Var 0)) (Abs TBool (Var 0))) (Var 0))).
Theorem multi_outside_b_refuted :
  valid w_mcf /\ member w_mcf = false /\
  SpecSb.prop_MultiPreserve w_mcf = Some false /\ SpecSf.prop_MultiPreserve w_mcf = Some true.
Proof. split; [eexists; vm_compute; reflexivity|]. vm_compute. repeat split; reflexivity. Qed.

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
Definition w_fix : Expr := (Abs TBool (Abs TBool (App (Abs TBool (Var 0)) (Var 0)))).
Theorem fix_soundness_refuted :
  valid w_fix /\ member w_fix = false /\ Sb.pstep w_fix <> Sf.pstep w_fix.
Proof. split; [eexists; vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. vm_compute. congruence. Qed.

(* MultiPreserve does not factor through alpha (S x) alone: same alpha, different verdicts. *)
Definition w_mna : Expr := (Abs TBool (App (App (Abs (TFun TBool TBool) (Var 0)) (Abs TBool (Var 0))) (Var 0))).
Theorem multi_not_alpha_factor :
  valid w_mna /\ alpha (Sb.pstep w_mna) = alpha (Sf.pstep w_mna) /\
  SpecSb.prop_MultiPreserve w_mna = Some false /\ SpecSf.prop_MultiPreserve w_mna = Some true.
Proof. split; [eexists; vm_compute; reflexivity|]. vm_compute. repeat split; reflexivity. Qed.

(* FOOTPRINT F = {valid x | Sb x <> Sf x}: r = ¬b is not exact (F ∖ b is nonempty). *)
Theorem footprint_F_minus_b : valid w_fix /\ member w_fix = false /\ Sb.pstep w_fix <> Sf.pstep w_fix.
Proof. exact fix_soundness_refuted. Qed.

(* ---- REFINED FIX SOUNDNESS (structural part): outside `hits` the buggy step keeps the type ---- *)

Lemma lookup_sub c i d : (Z.of_nat d <= Z.of_nat i)%Z ->
  lookup c (Z.of_nat i - Z.of_nat d) = nth_error c (i - d).
Proof. intros H. rewrite <- lookup_nat. f_equal. lia. Qed.

Lemma off_eq c m : off_by_one c (Z.of_nat m) = false -> nth_error c (S m) = nth_error c m.
Proof.
  unfold off_by_one. intros H. apply negb_false_iff in H.
  destruct (otyeqb_spec (lookup c (Z.of_nat m + 1)) (lookup c (Z.of_nat m))) as [E|]; [|discriminate].
  replace (Z.of_nat m + 1)%Z with (Z.of_nat (S m)) in E by lia. rewrite !lookup_nat in E. exact E.
Qed.

(* the up-shift of the argument, read in the redex's context (no down-shift follows) *)
Lemma shift_typ c a : forall D, arg_bad (toZ a) (Z.of_nat (List.length D)) c = false ->
  getTyp (D ++ c)%list (fgo 1 (Z.of_nat (List.length D)) a) = getTyp (D ++ c)%list a.
Proof.
  induction a as [i|b|t a IH|a1 IH1 a2 IH2]; intros D Hb.
  - rewrite fgo_var, Nat2Z.id, !getTyp_var. destruct (Nat.ltb_spec i (List.length D)); [reflexivity|].
    replace (Z.to_nat (Z.of_nat i + 1)) with (S i) by lia. rewrite !getTyp_var, !nth_error_app2 by lia.
    cbn [toZ arg_bad] in Hb.
    assert (E : (Z.of_nat i - Z.of_nat (List.length D) >=? 0)%Z = true) by (apply Z.geb_le; lia).
    rewrite E in Hb. simpl in Hb. replace (Z.of_nat i - Z.of_nat (List.length D))%Z with (Z.of_nat (i - List.length D)) in Hb by lia.
    apply off_eq in Hb. replace (S i - List.length D) with (S (i - List.length D)) by lia. exact Hb.
  - reflexivity.
  - rewrite fgo_abs, ZS, !getTyp_abs. f_equal. apply (IH (t :: D)).
    cbn [toZ arg_bad] in Hb. cbn [List.length]. replace (Z.of_nat (S (List.length D))) with (Z.of_nat (List.length D) + 1)%Z by lia. exact Hb.
  - cbn [toZ arg_bad] in Hb. apply orb_false_iff in Hb as [Hb1 Hb2].
    rewrite fgo_app, !getTyp_app, IH1, IH2 by auto. reflexivity.
Qed.

Lemma subst_typ c T a e : forall D s', getTyp (D ++ c)%list s' = getTyp c (fgo 1 0 a) ->
  getTyp c a = Some T ->
  body_bad (toZ e) (Z.of_nat (List.length D)) c (toZ a) = false ->
  getTyp (D ++ c)%list (Sb.subst (List.length D) s' e) = getTyp (D ++ T :: c)%list e.
Proof.
  induction e as [i|b|t e IH|e1 IH1 e2 IH2]; intros D s' Hs Ha Hb; simpl Sb.subst.
  - cbn [toZ body_bad] in Hb. apply orb_false_iff in Hb as [Hb1 Hb2].
    destruct (Nat.eqb_spec i (List.length D)) as [->|Hne].
    + rewrite Z.eqb_refl in Hb2. simpl in Hb2.
      rewrite Hs, getTyp_var, nth_error_app2, Nat.sub_diag by lia. simpl.
      pose proof (shift_typ c a [] Hb2) as L. simpl in L. rewrite L. exact Ha.
    + rewrite !getTyp_var. destruct (Nat.ltb_spec i (List.length D)).
      * rewrite !nth_error_app1 by lia. reflexivity.
      * rewrite !nth_error_app2 by lia.
        assert (E : (Z.of_nat i - Z.of_nat (List.length D) >=? 1)%Z = true) by (apply Z.geb_le; lia).
        rewrite E in Hb1. simpl in Hb1.
        replace (Z.of_nat i - Z.of_nat (List.length D) - 1)%Z with (Z.of_nat (i - List.length D - 1)) in Hb1 by lia.
        apply off_eq in Hb1.
        destruct (i - List.length D) as [|k] eqn:Ek; [lia|]. simpl.
        replace (S k - 1) with k in Hb1 by lia. replace (k - 0) with k in Hb1 by lia. exact Hb1.
  - reflexivity.
  - rewrite !getTyp_abs. f_equal. rewrite Nat.add_1_r.
    apply (IH (t :: D)); [simpl; rewrite shift1_typ; exact Hs|exact Ha|].
    cbn [toZ body_bad] in Hb. cbn [List.length]. replace (Z.of_nat (S (List.length D))) with (Z.of_nat (List.length D) + 1)%Z by lia. exact Hb.
  - cbn [toZ body_bad] in Hb. apply orb_false_iff in Hb as [Hb1 Hb2].
    rewrite !getTyp_app, IH1, IH2 by auto. reflexivity.
Qed.

Definition ok (e : Expr) (c : list Typ) : bool := negb (hits (toZ e) c).

Lemma step_typ e c T : getTyp c e = Some T -> hits (toZ e) c = false ->
  getTyp c (fromMaybe e (Sb.pstep e)) = Some T.
Proof.
  intros H Hh. apply (step_keeps_typ _ _ sb_is ok); [| | |exact H|].
  - intros t e0 c0. reflexivity.
  - intros e1 e2 c0 Hn. unfold ok. destruct e1 as [| |t' b'|];
      [| |exfalso; eapply Hn; eauto|]; cbn [toZ hits]; apply negb_orb.
  - intros t e1 e2 c0 U Hok HU H2 IH1 IH2. unfold ok in Hok. cbn [toZ hits] in Hok.
    apply negb_true_iff, orb_false_iff in Hok as [Hok Ha]. apply orb_false_iff in Hok as [Hbb Hb].
    unfold step_or_self in Hbb. rewrite !(zsos_toZ _ _ sb_is _ beta_corr) in Hbb.
    unfold Sb.substTop. rewrite sb_shift.
    pose proof (subst_typ c0 t (fromMaybe e2 (Sb.pstep e2)) (fromMaybe e1 (Sb.pstep e1)) [] (fgo 1 0 (fromMaybe e2 (Sb.pstep e2)))) as L.
    cbn [List.length app] in L. rewrite L.
    + apply IH1. unfold ok. unfold push in Hb. rewrite Hb. reflexivity.
    + reflexivity.
    + apply IH2; [unfold ok; rewrite Ha; reflexivity|exact H2].
    + exact Hbb.
  - unfold ok. rewrite Hh. reflexivity.
Qed.

(* REFINED FIX SOUNDNESS: ¬b ⇒ alpha(Sb x) = alpha(Sf x) *)
Theorem refined_fix_soundness x : valid x -> member x = false -> alpha (Sb.pstep x) = alpha (Sf.pstep x).
Proof.
  intros Hv Hm. unfold member in Hm. apply andb_false_iff in Hm as [Hh|Hr].
  - destruct Hv as [t Ht]. eapply fm_alpha; [exact sb_is|exact Ht|]. apply step_typ; auto.
  - exact (not_retypes_alpha _ _ sb_is _ beta_corr x Hv Hr).
Qed.

(* MultiPreserve, refined claim over all its S calls: covered. *)
Theorem multi_covered x : valid x -> (forall y, In y (calls 40 Sb.pstep x) -> member y = false) ->
  SpecSb.prop_MultiPreserve x = Some true /\ SpecSf.prop_MultiPreserve x = Some true.
Proof.
  intros Hv H. split; [|apply sf_correct; auto].
  rewrite sb_multi. exact (refined_covers_multi _ _ refined_fix_soundness x Hv H).
Qed.
