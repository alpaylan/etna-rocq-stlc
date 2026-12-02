(* etna-rocq-stlc shift_abs_no_incr (Rust stlc_4). S = pstep; Sb = RE.stlc.gen.Sb_shift_abs_no_incr,
   Sf = RE.stlc.gen.Sf; valid x = x closed and well-typed; P = SinglePreserve ∧ MultiPreserve
   (Spec.v, over Sb resp. Sf); b = Pred.member; alpha = type of the output. *)
From Coq Require Import List Arith Lia Bool ZArith.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.stlc.gen Require Import Base.
From RE.stlc.gen Require Sf SpecSf Sb_shift_abs_no_incr SpecSb_shift_abs_no_incr.
From RE.stlc Require Import StlcLib PredLib.
From RE.stlc.stlc_4 Require Import Pred.
Local Open Scope list_scope.
Module Sb := Sb_shift_abs_no_incr.
Module SpecSb := SpecSb_shift_abs_no_incr.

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

(* ---- REFINED FIX SOUNDNESS. The Rust simulation and Rocq's Sb differ (Rust's Var(-1) is
   permanent under this mutant's shift; Rocq clamps it to Var 0, which later shifts move). The
   relation R says: equal, except that a negative Rust index may stand for any Rocq term. A
   step keeps "R or the Rust term has a negative index"; a typable Rust term has none. ---- *)

Definition go_b (d : Z) :=
  fix go (c: Z) (e: Expr) :=
        match e with
        | Var n =>
            if n <? Z.to_nat c then Var n
            else Var (Z.to_nat ((Z.of_nat n) + d))
        | Bool b => Bool b
        | Abs t e => Abs t (go c e)
        | (App e1 e2) => App (go c e1) (go c e2)
        end.
Lemma sb_shift d e : Sb.shift d e = go_b d 0 e.
Proof. reflexivity. Qed.

Fixpoint HasNeg (z : ZExpr) : bool :=
  match z with
  | ZVar i => (i <? 0)%Z
  | ZBool _ => false
  | ZAbs _ b => HasNeg b
  | ZApp f a => HasNeg f || HasNeg a
  end.

Fixpoint R (z : ZExpr) (e : Expr) : Prop :=
  match z, e with
  | ZVar i, _ => (i < 0)%Z \/ e = Var (Z.to_nat i) /\ (0 <= i)%Z
  | ZBool b, Bool b' => b = b'
  | ZAbs t zb, Abs t' eb => t = t' /\ R zb eb
  | ZApp zf za, App ef ea => R zf ef /\ R za ea
  | _, _ => False
  end.

Definition Good z e := R z e \/ HasNeg z = true.

Lemma R_toZ e : R (toZ e) e.
Proof. induction e; simpl; auto. right. split; [f_equal; lia|lia]. Qed.

Lemma R_clean z e : R z e -> HasNeg z = false -> z = toZ e.
Proof.
  revert e; induction z as [i|b|t zb IH|zf IHf za IHa]; intros e H Hn; destruct e; simpl in *;
    try contradiction; try (destruct H as [H|[H ?]]; [apply Z.ltb_lt in H; congruence|discriminate]).
  - destruct H as [H|[H Hi]]; [apply Z.ltb_lt in H; congruence|]. injection H as ->. f_equal. lia.
  - subst. reflexivity.
  - destruct H as [-> H]. rewrite (IH e) by auto. reflexivity.
  - apply orb_false_iff in Hn as [H1 H2]. destruct H. rewrite (IHf e1), (IHa e2) by auto. reflexivity.
Qed.

Lemma typ_neg z c : HasNeg z = true -> typ_of c z = None.
Proof.
  revert c; induction z as [i|b|t zb IH|zf IHf za IHa]; intros c H; simpl in H.
  - apply lookup_neg. apply Z.ltb_lt. exact H.
  - discriminate.
  - simpl. rewrite IH; auto.
  - rewrite typ_of_app. apply orb_true_iff in H as [H|H]; [rewrite IHf|rewrite IHa]; auto.
    destruct (typ_of c zf) as [[|]|]; reflexivity.
Qed.

Lemma bshift_neg d z : HasNeg z = true -> HasNeg (bshift d z) = true.
Proof.
  induction z as [i|b|t zb IH|zf IHf za IHa]; intros H; simpl in H |- *.
  - rewrite H. simpl. exact H.
  - discriminate.
  - apply IH; auto.
  - apply orb_true_iff in H as [H|H]; [rewrite IHf|rewrite IHa]; auto using orb_true_r.
Qed.

Lemma shift_R d z : (-1 <= d)%Z -> forall e, R z e -> R (bshift d z) (go_b d 0 e).
Proof.
  intros Hd. induction z as [i|b|t zb IH|zf IHf za IHa]; intros e H.
  - simpl in H. destruct H as [H|[-> Hi]].
    + simpl. replace (i <? 0)%Z with true by (symmetry; apply Z.ltb_lt; lia). simpl. left. exact H.
    + simpl. replace (i <? 0)%Z with false by (symmetry; apply Z.ltb_ge; lia).
      destruct (Z.ltb_spec (i + d) 0); [left; lia|right; split; [f_equal; lia|lia]].
  - destruct e; simpl in H; try contradiction. subst. reflexivity.
  - destruct e; simpl in H; try contradiction. destruct H as [<- H]. simpl. split; auto.
  - destruct e; simpl in H; try contradiction. destruct H. simpl. split; auto.
Qed.

Lemma shift_Good d z e : (-1 <= d)%Z -> Good z e -> Good (bshift d z) (go_b d 0 e).
Proof. intros Hd [H|H]; [left; apply shift_R; auto|right; apply bshift_neg; auto]. Qed.

Lemma bsubst_neg z : forall n s, (0 <= n)%Z -> HasNeg z = true -> HasNeg (bsubst n s z) = true.
Proof.
  induction z as [i|b|t zb IH|zf IHf za IHa]; intros n s Hn H; simpl in H |- *.
  - apply Z.ltb_lt in H. replace (i =? n)%Z with false by (symmetry; apply Z.eqb_neq; lia).
    simpl. apply Z.ltb_lt. exact H.
  - discriminate.
  - apply IH; auto. lia.
  - apply orb_true_iff in H as [H|H]; [rewrite IHf|rewrite IHa]; auto using orb_true_r.
Qed.

Lemma subst_Good z : forall e n s s', Good s s' -> R z e ->
  Good (bsubst (Z.of_nat n) s z) (Sb.subst n s' e).
Proof.
  induction z as [i|b|t zb IH|zf IHf za IHa]; intros e n s s' Hs H.
  - simpl in H. destruct H as [H|[-> Hi]].
    + left. simpl. replace (i =? Z.of_nat n)%Z with false by (symmetry; apply Z.eqb_neq; lia). simpl. left. exact H.
    + simpl. replace i with (Z.of_nat (Z.to_nat i)) at 1 by lia.
      rewrite Zeqb_nat. destruct (Nat.eqb (Z.to_nat i) n); [exact Hs|].
      left. simpl. right. split; [reflexivity|lia].
  - destruct e; simpl in H; try contradiction. subst. left. reflexivity.
  - destruct e; simpl in H; try contradiction. destruct H as [<- H]. simpl.
    replace (Z.of_nat n + 1)%Z with (Z.of_nat (n + 1)) by lia.
    assert (Hs1 : Good (bshift 1 s) (Sb.shift 1 s')) by (rewrite sb_shift; apply shift_Good; auto; lia).
    destruct (IH e (n + 1) _ _ Hs1 H) as [G|G]; [left; simpl; auto|right; simpl; exact G].
  - destruct e; simpl in H; try contradiction. destruct H as [H1 H2]. simpl.
    destruct (IHf e1 n s s' Hs H1) as [G1|G1], (IHa e2 n s s' Hs H2) as [G2|G2].
    + left. simpl. auto.
    + right. simpl. rewrite G2. apply orb_true_r.
    + right. simpl. rewrite G1. reflexivity.
    + right. simpl. rewrite G1. reflexivity.
Qed.

Lemma beta_Good s s' z e : Good s s' -> Good z e -> Good (beta s z) (Sb.substTop s' e).
Proof.
  intros Hs [H|H].
  - unfold beta, bsubst_top, Sb.substTop. rewrite sb_shift. apply shift_Good; [lia|].
    apply (subst_Good z e 0); auto. rewrite sb_shift. apply shift_Good; auto. lia.
  - right. unfold beta, bsubst_top. apply bshift_neg, bsubst_neg; auto. lia.
Qed.

Definition zfm (z : ZExpr) : ZExpr := match zpstep beta z with Some v => v | None => z end.

Lemma zpstep_app_nonabs zf za : (forall t b, zf <> ZAbs t b) ->
  zpstep beta (ZApp zf za) = match zpstep beta zf, zpstep beta za with
    | None, None => None
    | mf, ma => Some (ZApp (match mf with Some v => v | None => zf end) (match ma with Some v => v | None => za end)) end.
Proof. intros H. destruct zf; try reflexivity. exfalso. eapply H; eauto. Qed.

Lemma Good_app zf za ef ea : Good zf ef -> Good za ea -> Good (ZApp zf za) (App ef ea).
Proof.
  intros [H1|H1] [H2|H2]; [left; simpl; auto|right; simpl; rewrite H2; apply orb_true_r|right; simpl; rewrite H1; reflexivity|right; simpl; rewrite H1; reflexivity].
Qed.

Lemma step_Good z : forall e, R z e -> Good (zfm z) (fromMaybe e (Sb.pstep e)).
Proof.
  destruct sb_is as (V & B & A & Rd & N).
  induction z as [i|b|t zb IH|zf IHf za IHa]; intros e H.
  - simpl in H. destruct H as [H|[-> Hi]].
    + right. unfold zfm. simpl. apply Z.ltb_lt. exact H.
    + left. unfold zfm. simpl. try rewrite V; simpl. right. split; [reflexivity|lia].
  - destruct e; simpl in H; try contradiction. subst. left. unfold zfm. simpl. try rewrite B; reflexivity.
  - destruct e; simpl in H; try contradiction. destruct H as [<- H]. rewrite A.
    specialize (IH e H). unfold zfm in *. simpl.
    destruct (zpstep beta zb), (Sb.pstep e); cbn [fromMaybe option_map] in *;
      (destruct IH as [G|G]; [left; simpl; auto|right; simpl; exact G]).
  - destruct e as [| | |ef ea]; simpl in H; try contradiction. destruct H as [H1 H2].
    destruct zf as [i|b|t zb|zf1 zf2].
    + (* the Rust function position is a variable *)
      simpl in H1. destruct H1 as [H1|[-> Hi]].
      * right. unfold zfm. rewrite zpstep_app_nonabs by discriminate. simpl.
        destruct (zpstep beta za); simpl; apply orb_true_iff; left; apply Z.ltb_lt; exact H1.
      * rewrite N by discriminate. unfold zfm. rewrite zpstep_app_nonabs by discriminate. try rewrite V.
        specialize (IHa _ H2). unfold zfm in IHa. cbn [zpstep].
        destruct (zpstep beta za), (Sb.pstep ea); cbn [app_step fromMaybe] in *;
          apply Good_app; auto; left; simpl; right; split; auto.
    + destruct ef; simpl in H1; try contradiction. subst.
      rewrite N by discriminate. unfold zfm. rewrite zpstep_app_nonabs by discriminate. try rewrite B.
      specialize (IHa _ H2). unfold zfm in IHa. cbn [zpstep].
      destruct (zpstep beta za), (Sb.pstep ea); cbn [app_step fromMaybe] in *;
        apply Good_app; auto; left; reflexivity.
    + destruct ef as [| |t' eb|]; simpl in H1; try contradiction. destruct H1 as [<- Hb].
      rewrite Rd. unfold zfm. cbn [zpstep fromMaybe].
      specialize (IHf (Abs t eb) (conj eq_refl Hb)). specialize (IHa _ H2). unfold zfm in IHf, IHa.
      rewrite A in IHf. cbn [zpstep] in IHf.
      apply beta_Good.
      * destruct (zpstep beta za); exact IHa.
      * destruct (zpstep beta zb), (Sb.pstep eb); cbn [fromMaybe option_map] in IHf |- *;
          (destruct IHf as [G|G]; [left; destruct G; auto|right; exact G]).
    + destruct ef as [| | |ef1 ef2]; simpl in H1; try contradiction.
      rewrite N by discriminate. unfold zfm. rewrite zpstep_app_nonabs by discriminate.
      specialize (IHf (App ef1 ef2) H1). specialize (IHa _ H2). unfold zfm in IHf, IHa.
      destruct (zpstep beta (ZApp zf1 zf2)), (zpstep beta za), (Sb.pstep (App ef1 ef2)), (Sb.pstep ea);
        cbn [app_step fromMaybe] in *; apply Good_app; auto.
Qed.

(* REFINED FIX SOUNDNESS: ¬b ⇒ alpha(Sb x) = alpha(Sf x) *)
Theorem refined_fix_soundness x : valid x -> member x = false -> alpha (Sb.pstep x) = alpha (Sf.pstep x).
Proof.
  intros [t Ht] Hm. unfold member, member_sim, first_step_breaks in Hm.
  rewrite typ_of_toZ, Ht in Hm. apply orb_false_iff in Hm as [Hm _].
  pose proof (zpstep_none_toZ beta _ _ sb_is x) as Hn.
  pose proof (step_Good (toZ x) x (R_toZ x)) as G. unfold zfm in G.
  destruct (zpstep beta (toZ x)) as [o|] eqn:Eo.
  - apply negb_false_iff, same_typ_true in Hm.
    eapply fm_alpha; [exact sb_is|exact Ht|].
    destruct G as [G|G]; [|rewrite typ_neg in Hm; [discriminate|exact G]].
    assert (Cl : HasNeg o = false) by (destruct (HasNeg o) eqn:E; auto; rewrite typ_neg in Hm; [discriminate|exact E]).
    rewrite (R_clean _ _ G Cl), typ_of_toZ in Hm. exact Hm.
  - assert (E : Sb.pstep x = None) by (apply Hn; reflexivity).
    pose proof (is_pstep_none _ _ _ _ sb_is sf_is_pstep x) as Hn2.
    unfold alpha. rewrite E. rewrite (proj1 Hn2 E). reflexivity.
Qed.

(* MultiPreserve, refined claim over all its S calls: covered. *)
Theorem multi_covered x : valid x -> (forall y, In y (calls 40 Sb.pstep x) -> member y = false) ->
  SpecSb.prop_MultiPreserve x = Some true /\ SpecSf.prop_MultiPreserve x = Some true.
Proof.
  intros Hv H. split; [|apply sf_correct; auto].
  rewrite sb_multi. exact (refined_covers_multi _ _ refined_fix_soundness x Hv H).
Qed.
