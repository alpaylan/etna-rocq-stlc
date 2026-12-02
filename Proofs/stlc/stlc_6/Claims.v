(* etna-rocq-stlc subst_var_none (Rust stlc_6). S = pstep; Sb = RE.stlc.gen.Sb_subst_var_none,
   Sf = RE.stlc.gen.Sf; valid x = x closed and well-typed; P = SinglePreserve ∧ MultiPreserve
   (Spec.v, over Sb resp. Sf); b = Pred.member; alpha = type of the output. *)
From Coq Require Import List Arith Lia Bool ZArith.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.stlc.gen Require Import Base.
From RE.stlc.gen Require Sf SpecSf Sb_subst_var_none SpecSb_subst_var_none.
From RE.stlc Require Import StlcLib PredLib.
From RE.stlc.stlc_6 Require Import Pred.
Local Open Scope list_scope.
Module Sb := Sb_subst_var_none.
Module SpecSb := SpecSb_subst_var_none.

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
Definition w_fix : Expr := (App (Abs TBool (Abs TBool (Var 1))) (Bool true)).
Theorem fix_soundness_refuted :
  valid w_fix /\ member w_fix = false /\ Sb.pstep w_fix <> Sf.pstep w_fix.
Proof. split; [eexists; vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. vm_compute. congruence. Qed.

(* MultiPreserve does not factor through alpha (S x) alone: same alpha, different verdicts. *)
Definition w_mna : Expr := (App (App (Abs TBool (Abs TBool (Var 0))) (Bool true)) (Bool true)).
Theorem multi_not_alpha_factor :
  valid w_mna /\ alpha (Sb.pstep w_mna) = alpha (Sf.pstep w_mna) /\
  SpecSb.prop_MultiPreserve w_mna = Some false /\ SpecSf.prop_MultiPreserve w_mna = Some true.
Proof. split; [eexists; vm_compute; reflexivity|]. vm_compute. repeat split; reflexivity. Qed.

(* FOOTPRINT F = {valid x | Sb x <> Sf x}: r = ¬b is not exact (F ∖ b is nonempty). *)
Theorem footprint_F_minus_b : valid w_fix /\ member w_fix = false /\ Sb.pstep w_fix <> Sf.pstep w_fix.
Proof. exact fix_soundness_refuted. Qed.

(* BUG SOUNDNESS refuted (also for SinglePreserve alone): at a redex under a binder whose body
   is its own bound variable, the Rust step leaves Var(-1) (untypable); Rocq's Z.to_nat clamps it
   to Var 0, which the outer binder types correctly. *)
Definition w_bug : Expr := (Abs TBool (App (Abs TBool (Var 0)) (Bool true))).
Theorem bug_soundness_refuted :
  valid w_bug /\ member w_bug = true /\ P_sb w_bug /\
  SpecSb.prop_SinglePreserve w_bug = Some true /\ SpecSb.prop_MultiPreserve w_bug = Some true.
Proof. split; [eexists; vm_compute; reflexivity|]. unfold P_sb. vm_compute. repeat split; congruence. Qed.

(* b ∖ F is nonempty: b holds, Sb and Sf agree. *)
Definition w_bF : Expr := (Abs TBool (App (Abs TBool (Var 0)) (Var 0))).
Theorem footprint_b_minus_F : valid w_bF /\ member w_bF = true /\ Sb.pstep w_bF = Sf.pstep w_bF.
Proof. split; [eexists; vm_compute; reflexivity|]. vm_compute. split; reflexivity. Qed.

(* MultiPreserve: ¬b at x alone does not give it on Sb. *)
Definition w_mcf : Expr := (App (App (Abs TBool (Abs TBool (Var 0))) (Bool true)) (Bool true)).
Theorem multi_outside_b_refuted :
  valid w_mcf /\ member w_mcf = false /\
  SpecSb.prop_MultiPreserve w_mcf = Some false /\ SpecSf.prop_MultiPreserve w_mcf = Some true.
Proof. split; [eexists; vm_compute; reflexivity|]. vm_compute. repeat split; reflexivity. Qed.

(* ---- REFINED FIX SOUNDNESS. Sb's contraction ignores the argument: substTop s e is e shifted
   down. Outside `hits`, every occurrence of a fired redex's binder in its stepped body sits under
   a surviving binder whose outermost one has the binder's type, so the down-shift retypes
   nothing. OG is that property on the stepped body (Rocq side); bad_occ is it on the unstepped
   body (the predicate). ---- *)

Lemma sb_shift d e : Sb.shift d e = fgo d 0 e.
Proof. reflexivity. Qed.

Lemma subst_id e : forall n s, Sb.subst n s e = e.
Proof. induction e as [m|b|t e IH|e1 IH1 e2 IH2]; intros n s; simpl; f_equal; auto. Qed.

Lemma substTop_eq s e : Sb.substTop s e = fgo (-1) 0 e.
Proof. unfold Sb.substTop. rewrite subst_id, sb_shift. reflexivity. Qed.

(* occurrences of index j (k surviving binders crossed, the outermost of type first) are fine *)
Fixpoint OG (e : Expr) (T : Typ) (j k : nat) (first : Typ) : bool :=
  match e with
  | Var i => if Nat.eqb i j then negb (Nat.eqb k 0) && tyeqb first T else true
  | Bool _ => true
  | Abs ty b => if Nat.eqb k 0 then OG b T (S j) 1 ty else OG b T (S j) (S k) first
  | App f a => OG f T j k first && OG a T j k first
  end.

Lemma nth_last (D : list Typ) T : D <> [] -> nth_error D (List.length D - 1) = Some (List.last D T).
Proof.
  induction D as [|a D IH]; intros H; [congruence|]. destruct D as [|b D']; [reflexivity|].
  cbn [List.length] in IH |- *. replace (S (S (List.length D')) - 1) with (S (S (List.length D') - 1)) by lia.
  cbn [nth_error]. rewrite IH by congruence. reflexivity.
Qed.

Lemma down_typ c T e : forall D, OG e T (List.length D) (List.length D) (List.last D T) = true ->
  getTyp (D ++ c)%list (fgo (-1) (Z.of_nat (List.length D)) e) = getTyp (D ++ T :: c)%list e.
Proof.
  induction e as [i|b|t e IH|e1 IH1 e2 IH2]; intros D H.
  - rewrite fgo_var, Nat2Z.id, getTyp_var. cbn [OG] in H. destruct (Nat.ltb_spec i (List.length D)).
    + rewrite getTyp_var, !nth_error_app1 by lia. reflexivity.
    + rewrite getTyp_var. destruct (Nat.eqb_spec i (List.length D)) as [->|Hne].
      * apply andb_true_iff in H as [H1 H2]. apply negb_true_iff, Nat.eqb_neq in H1.
        assert (DN : D <> []) by (destruct D; simpl in *; congruence).
        replace (Z.to_nat (Z.of_nat (List.length D) + -1)) with (List.length D - 1) by lia.
        rewrite nth_error_app1 by lia. rewrite (nth_last D T DN).
        rewrite nth_error_app2, Nat.sub_diag by lia. simpl.
        destruct (tyeqb_spec (List.last D T) T); [rewrite e; reflexivity|discriminate].
      * replace (Z.to_nat (Z.of_nat i + -1)) with (i - 1) by lia. rewrite !nth_error_app2 by lia.
        destruct (i - List.length D) as [|k] eqn:Ek; [lia|]. simpl. f_equal. lia.
  - reflexivity.
  - rewrite fgo_abs, ZS, !getTyp_abs. f_equal. apply (IH (t :: D)).
    cbn [OG] in H. cbn [List.length]. destruct D as [|d D].
    + exact H.
    + replace (Nat.eqb (List.length (d :: D)) 0) with false in H by reflexivity.
      replace (List.last (t :: d :: D) T) with (List.last (d :: D) T) by reflexivity. exact H.
  - cbn [OG] in H. apply andb_true_iff in H as [H1 H2].
    rewrite fgo_app, !getTyp_app, IH1, IH2 by auto. reflexivity.
Qed.

Lemma OG_top0 e T f : OG e T 0 0 f = true -> top0 e = false.
Proof.
  induction e as [i|b|t e IH|e1 IH1 e2 IH2]; simpl; intros H; auto.
  - destruct (Nat.eqb i 0); simpl in H; [discriminate|reflexivity].
  - apply andb_true_iff in H as [H1 H2]. rewrite IH1, IH2; auto.
Qed.

(* the inner contraction's down-shift moves the binder's index from j+1 to j *)
Lemma OG_down b : forall c j k first T, (0 < c \/ top0 b = false) ->
  OG b T (j + 1 + c) k first = true -> OG (fgo (-1) (Z.of_nat c) b) T (j + c) k first = true.
Proof.
  induction b as [i|bb|t b IH|b1 IH1 b2 IH2]; intros c j k first T Hc H.
  - rewrite fgo_var, Nat2Z.id. cbn [OG] in H |- *. destruct (Nat.ltb_spec i c).
    + cbn [OG]. replace (Nat.eqb i (j + c)) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
    + cbn [OG]. destruct Hc as [Hc|Hc]; [|simpl in Hc; apply Nat.eqb_neq in Hc].
      all: replace (Z.to_nat (Z.of_nat i + -1)) with (i - 1) by lia.
      all: destruct (Nat.eqb_spec (i - 1) (j + c)), (Nat.eqb_spec i (j + 1 + c)); try lia; auto.
  - reflexivity.
  - rewrite fgo_abs, ZS. cbn [OG] in H |- *.
    replace (S (j + 1 + c)) with (j + 1 + S c) in H by lia. replace (S (j + c)) with (j + S c) by lia.
    destruct (Nat.eqb k 0); apply IH; auto; lia.
  - rewrite fgo_app. cbn [OG] in H |- *. apply andb_true_iff in H as [H1 H2]. simpl in Hc.
    rewrite IH1, IH2; auto; destruct Hc as [Hc|Hc]; auto; apply orb_false_iff in Hc; tauto.
Qed.

Fixpoint esize (e : Expr) : nat :=
  match e with Var _ | Bool _ => 1 | Abs _ b => S (esize b) | App f a => S (esize f + esize a) end.

(* bad_occ false (on the unstepped term) gives OG on the stepped term *)
Lemma bad_occ_OG n : forall e, esize e <= n -> forall T j k first,
  bad_occ (toZ e) T (Z.of_nat j) (Z.of_nat k) first = false -> hits (toZ e) = false ->
  OG (fromMaybe e (Sb.pstep e)) T j k first = true.
Proof.
  destruct sb_is as (V & B & A & Rd & N).
  induction n as [|n IHn]; intros e Hs T j k first Hb Hh; [destruct e; simpl in Hs; lia|].
  destruct e as [i|bb|t b|e1 e2].
  - rewrite V. cbn [fromMaybe OG]. cbn [toZ bad_occ] in Hb. rewrite Zeqb_nat in Hb.
    destruct (Nat.eqb i j); simpl in Hb; auto.
    replace (Z.of_nat k =? 0)%Z with (Nat.eqb k 0) in Hb by (rewrite <- Zeqb_nat; reflexivity).
    destruct (Nat.eqb k 0), (tyeqb first T); simpl in *; congruence.
  - rewrite B. reflexivity.
  - rewrite A. cbn [toZ bad_occ hits] in Hb, Hh. simpl in Hs.
    assert (IHb : forall j' k' f', bad_occ (toZ b) T (Z.of_nat j') (Z.of_nat k') f' = false ->
                  OG (fromMaybe b (Sb.pstep b)) T j' k' f' = true) by (intros; apply IHn; auto; lia).
    destruct (Sb.pstep b) as [b'|] eqn:Eb; cbn [fromMaybe option_map OG].
    all: replace (Z.of_nat k =? 0)%Z with (Nat.eqb k 0) in Hb by (rewrite <- Zeqb_nat; reflexivity).
    all: replace (Z.of_nat j + 1)%Z with (Z.of_nat (S j)) in Hb by lia.
    all: destruct (Nat.eqb k 0); [replace 1%Z with (Z.of_nat 1) in Hb by reflexivity|replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) in Hb by lia].
    all: specialize (IHb _ _ _ Hb); try rewrite Eb in IHb; cbn [fromMaybe] in IHb; exact IHb.
  - simpl in Hs. destruct (classic_abs e1) as [[t [b ->]]|Hn].
    + rewrite Rd. cbn [fromMaybe]. rewrite substTop_eq.
      cbn [toZ bad_occ hits] in Hb, Hh. apply orb_false_iff in Hh as [Hh1 Hh2].
      replace (Z.of_nat j + 1)%Z with (Z.of_nat (j + 1)) in Hb by lia.
      simpl in Hs.
      pose proof (IHn b ltac:(lia) T (j + 1) k first Hb Hh2) as O1.
      pose proof (IHn b ltac:(lia) t 0 0 t Hh1 Hh2) as O2.
      replace j with (j + 0) by lia. apply (OG_down _ 0); [right; eapply OG_top0; exact O2|].
      replace (j + 1 + 0) with (j + 1) by lia. exact O1.
    + rewrite N by exact Hn.
      assert (E : forall T' j' k' f', bad_occ (ZApp (toZ e1) (toZ e2)) T' j' k' f' =
                    bad_occ (toZ e1) T' j' k' f' || bad_occ (toZ e2) T' j' k' f').
      { intros. destruct e1; [reflexivity|reflexivity| |reflexivity]. exfalso; eapply Hn; eauto. }
      assert (E2 : hits (ZApp (toZ e1) (toZ e2)) = hits (toZ e1) || hits (toZ e2)).
      { destruct e1; [reflexivity|reflexivity| |reflexivity]. exfalso; eapply Hn; eauto. }
      change (toZ (App e1 e2)) with (ZApp (toZ e1) (toZ e2)) in Hb, Hh.
      rewrite E in Hb. rewrite E2 in Hh. apply orb_false_iff in Hb as [Hb1 Hb2]. apply orb_false_iff in Hh as [Hh1 Hh2].
      pose proof (IHn e1 ltac:(lia) T j k first Hb1 Hh1) as O1.
      pose proof (IHn e2 ltac:(lia) T j k first Hb2 Hh2) as O2.
      destruct (Sb.pstep e1), (Sb.pstep e2); cbn [app_step fromMaybe OG] in *; rewrite ?O1, ?O2; auto.
Qed.

Definition ok (e : Expr) (c : list Typ) : bool := negb (hits (toZ e)).

Lemma step_typ e c T : getTyp c e = Some T -> hits (toZ e) = false ->
  getTyp c (fromMaybe e (Sb.pstep e)) = Some T.
Proof.
  intros H Hh. apply (step_keeps_typ _ _ sb_is ok); [| | |exact H|].
  - intros t e0 c0. reflexivity.
  - intros e1 e2 c0 Hn. unfold ok. destruct e1 as [| |t' b'|];
      [| |exfalso; eapply Hn; eauto|]; cbn [toZ hits]; apply negb_orb.
  - intros t e1 e2 c0 U Hok HU H2 IH1 IH2. unfold ok in Hok. cbn [toZ hits] in Hok.
    apply negb_true_iff, orb_false_iff in Hok as [Hbb Hb].
    rewrite substTop_eq.
    pose proof (down_typ c0 t (fromMaybe e1 (Sb.pstep e1)) []) as L. cbn [List.length app List.last Z.of_nat] in L.
    rewrite L.
    + apply IH1. unfold ok. rewrite Hb. reflexivity.
    + apply (bad_occ_OG (esize e1) e1 (le_n _) t 0 0 t); auto.
  - unfold ok. rewrite Hh. reflexivity.
Qed.

(* REFINED FIX SOUNDNESS: ¬b ⇒ alpha(Sb x) = alpha(Sf x) *)
Theorem refined_fix_soundness x : valid x -> member x = false -> alpha (Sb.pstep x) = alpha (Sf.pstep x).
Proof.
  intros [t Ht] Hm. eapply fm_alpha; [exact sb_is|exact Ht|]. apply step_typ; auto.
Qed.

(* MultiPreserve, refined claim over all its S calls: covered. *)
Theorem multi_covered x : valid x -> (forall y, In y (calls 40 Sb.pstep x) -> member y = false) ->
  SpecSb.prop_MultiPreserve x = Some true /\ SpecSf.prop_MultiPreserve x = Some true.
Proof.
  intros Hv H. split; [|apply sf_correct; auto].
  rewrite sb_multi. exact (refined_covers_multi _ _ refined_fix_soundness x Hv H).
Qed.
