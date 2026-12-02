(* The vocabulary the Rust predicates (etna-stlc/stlc_N/check/src/pred.rs) share, in Gallina.
   The Rust Expr has i32 indices: ZExpr is it with Z indices (no i32 overflow can occur on the
   terms involved; indices are bounded by term depth). A Rocq input x : Expr is seen by the
   predicate as toZ x. Typ is the same type on both sides. Rust's `clone`/`copy_ctx` are the
   identity here; TCtx/Ctx (a cons list) is list Typ. *)
From Coq Require Import List Arith Lia Bool ZArith.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.stlc.gen Require Import Base.
From RE.stlc Require Import StlcLib.
Local Open Scope list_scope.

Inductive ZExpr :=
| ZVar : Z -> ZExpr
| ZBool : bool -> ZExpr
| ZAbs : Typ -> ZExpr -> ZExpr
| ZApp : ZExpr -> ZExpr -> ZExpr.

Fixpoint toZ (e : Expr) : ZExpr :=
  match e with
  | Var n => ZVar (Z.of_nat n)
  | Bool b => ZBool b
  | Abs t b => ZAbs t (toZ b)
  | App f a => ZApp (toZ f) (toZ a)
  end.

Lemma toZ_inj e1 e2 : toZ e1 = toZ e2 -> e1 = e2.
Proof.
  revert e2; induction e1; destruct e2; simpl; intros H; try discriminate; injection H; intros;
    f_equal; auto; lia.
Qed.

(* lookup: "The type bound at de Bruijn index i in ctx (None: out of scope or negative)." *)
Fixpoint lookup (ctx : list Typ) (i : Z) : option Typ :=
  match ctx with
  | [] => None
  | t :: rest => if (i <? 0)%Z then None else if (i =? 0)%Z then Some t else lookup rest (i - 1)
  end.

(* typ_of: the workload's get_typ over a cons-list context (identical in every pred.rs). *)
Fixpoint typ_of (ctx : list Typ) (e : ZExpr) : option Typ :=
  match e with
  | ZVar i => lookup ctx i
  | ZBool _ => Some TBool
  | ZAbs t body => match typ_of (t :: ctx) body with Some r => Some (TFun t r) | None => None end
  | ZApp f a =>
      match typ_of ctx f, typ_of ctx a with
      | Some (TFun p r), Some at_ => if tyeqb p at_ then Some r else None
      | _, _ => None
      end
  end.

(* same_typ (stlc_1..5): "Whether the optional type ot is exactly t." *)
Definition same_typ (ot : option Typ) (t : Typ) : bool :=
  match ot with Some u => tyeqb u t | None => false end.

(* Rust `!=` / `==` on Option<Typ> *)
Definition otyeqb (a b : option Typ) : bool :=
  match a, b with Some x, Some y => tyeqb x y | None, None => true | _, _ => false end.

Lemma otyeqb_spec a b : reflect (a = b) (otyeqb a b).
Proof.
  destruct a as [x|], b as [y|]; simpl; try (constructor; congruence).
  destruct (tyeqb_spec x y); constructor; congruence.
Qed.

Lemma lookup_nat ctx n : lookup ctx (Z.of_nat n) = nth_error ctx n.
Proof.
  revert n; induction ctx as [|t r IH]; intros n; [destruct n; reflexivity|].
  simpl. destruct n as [|n].
  - reflexivity.
  - assert (H1 : (Z.of_nat (S n) <? 0)%Z = false) by (apply Z.ltb_ge; lia).
    assert (H2 : (Z.of_nat (S n) =? 0)%Z = false) by (apply Z.eqb_neq; lia).
    rewrite H1, H2.
    replace (Z.of_nat (S n) - 1)%Z with (Z.of_nat n) by lia. apply IH.
Qed.

Lemma lookup_neg ctx i : (i < 0)%Z -> lookup ctx i = None.
Proof. destruct ctx; simpl; [auto|]. intros H. assert (H1 : (i <? 0)%Z = true) by (apply Z.ltb_lt; lia). rewrite H1. auto. Qed.

Lemma typ_of_app ctx f a : typ_of ctx (ZApp f a) = appT (typ_of ctx f) (typ_of ctx a).
Proof. simpl. destruct (typ_of ctx f) as [[|p r]|], (typ_of ctx a); reflexivity. Qed.
Lemma typ_of_abs ctx t b : typ_of ctx (ZAbs t b) = option_map (TFun t) (typ_of (t :: ctx) b).
Proof. simpl. destruct (typ_of (t :: ctx) b); reflexivity. Qed.

Lemma typ_of_toZ e : forall ctx, typ_of ctx (toZ e) = getTyp ctx e.
Proof.
  induction e as [n|b|t e IH|e1 IH1 e2 IH2]; intros ctx.
  - apply lookup_nat.
  - reflexivity.
  - change (toZ (Abs t e)) with (ZAbs t (toZ e)). rewrite typ_of_abs, getTyp_abs, IH. reflexivity.
  - change (toZ (App e1 e2)) with (ZApp (toZ e1) (toZ e2)). rewrite typ_of_app, getTyp_app, IH1, IH2. reflexivity.
Qed.

(* The skeleton every simulating pred.rs (stlc_1..5) copies: `bstep`, the parallel step with
   the predicate's own contraction beta s e (s the stepped argument, e the stepped body). The
   Rust `step_or_self` (bstep or the term itself) is inlined. *)
Fixpoint zpstep (beta : ZExpr -> ZExpr -> ZExpr) (e : ZExpr) : option ZExpr :=
  match e with
  | ZAbs t body => match zpstep beta body with Some b => Some (ZAbs t b) | None => None end
  | ZApp f a =>
      match f with
      | ZAbs _ body =>
          let bp := match zpstep beta body with Some v => v | None => body end in
          let ap := match zpstep beta a with Some v => v | None => a end in
          Some (beta ap bp)
      | _ =>
          match zpstep beta f, zpstep beta a with
          | None, None => None
          | mf, ma =>
              let nf := match mf with Some v => v | None => f end in
              let na := match ma with Some v => v | None => a end in
              Some (ZApp nf na)
          end
      end
  | ZVar _ | ZBool _ => None
  end.

(* The skeleton of `step_or_self` in stlc_7..10 (recursive, no Option). *)
Fixpoint zsos (beta : ZExpr -> ZExpr -> ZExpr) (e : ZExpr) : ZExpr :=
  match e with
  | ZVar _ | ZBool _ => e
  | ZAbs t b => ZAbs t (zsos beta b)
  | ZApp f a =>
      match f with
      | ZAbs _ e1 => beta (zsos beta a) (zsos beta e1)
      | _ => ZApp (zsos beta f) (zsos beta a)
      end
  end.

(* `iterate_breaks`'s loop (stlc_1..5): `while k < 40 { match bstep(&cur) { Some(n) => cur = n,
   None => k = 40 } k = k + 1 }`, i.e. up to k steps, stopping at a term with no step. *)
Fixpoint zloop (beta : ZExpr -> ZExpr -> ZExpr) (k : nat) (cur : ZExpr) : ZExpr :=
  match k with
  | O => cur
  | S k' => match zpstep beta cur with Some n => zloop beta k' n | None => cur end
  end.

(* ---------- correspondence with a Rocq-side step ---------- *)

Section Corr.
  Variable betaN : Expr -> Expr -> Expr.
  Variable S : Expr -> option Expr.
  Hypothesis HS : IsPstep betaN S.
  Variable betaZ : ZExpr -> ZExpr -> ZExpr.
  Hypothesis Hb : forall s e, toZ (betaN s e) = betaZ (toZ s) (toZ e).

  Lemma fm_toZ e o : toZ (fromMaybe e o) = match option_map toZ o with Some v => v | None => toZ e end.
  Proof. destruct o; reflexivity. Qed.

  Lemma zabs_inv t z o : zpstep betaZ (ZAbs t z) = option_map toZ (option_map (Abs t) o) ->
    zpstep betaZ z = option_map toZ o.
  Proof.
    simpl. destruct (zpstep betaZ z), o; simpl; intros H; try discriminate; auto.
    injection H as H. rewrite H. reflexivity.
  Qed.

  Theorem zpstep_toZ e : zpstep betaZ (toZ e) = option_map toZ (S e).
  Proof.
    destruct HS as (V & B & A & R & N).
    induction e as [n|b|t e IH|e1 IH1 e2 IH2].
    - rewrite V. reflexivity.
    - rewrite B. reflexivity.
    - rewrite A. simpl. rewrite IH. destruct (S e); reflexivity.
    - destruct (classic_abs e1) as [[t [b ->]]|Hn].
      + rewrite R. rewrite A in IH1. simpl toZ in IH1 |- *.
        assert (Hb' : zpstep betaZ (toZ b) = option_map toZ (S b)).
        { apply (zabs_inv t). exact IH1. }
        cbn [zpstep]. rewrite Hb', IH2. cbn [option_map]. rewrite Hb, !fm_toZ. reflexivity.
      + rewrite N by exact Hn. change (toZ (App e1 e2)) with (ZApp (toZ e1) (toZ e2)).
        assert (E : zpstep betaZ (ZApp (toZ e1) (toZ e2)) =
          match zpstep betaZ (toZ e1), zpstep betaZ (toZ e2) with
          | None, None => None
          | mf, ma => Some (ZApp (match mf with Some v => v | None => toZ e1 end)
                                 (match ma with Some v => v | None => toZ e2 end)) end).
        { destruct e1; [reflexivity|reflexivity| |reflexivity]. exfalso; eapply Hn; eauto. }
        rewrite E, IH1, IH2. destruct (S e1), (S e2); reflexivity.
  Qed.

  Theorem zsos_toZ e : zsos betaZ (toZ e) = toZ (fromMaybe e (S e)).
  Proof.
    destruct HS as (V & B & A & R & N).
    induction e as [n|b|t e IH|e1 IH1 e2 IH2].
    - rewrite V. reflexivity.
    - rewrite B. reflexivity.
    - rewrite A. simpl. rewrite IH. destruct (S e); reflexivity.
    - destruct (classic_abs e1) as [[t [b ->]]|Hn].
      + rewrite R. rewrite A in IH1. simpl toZ in IH1 |- *.
        assert (Hb' : zsos betaZ (toZ b) = toZ (fromMaybe b (S b))).
        { revert IH1. cbn [zsos]. destruct (S b); cbn [fromMaybe option_map toZ]; intros H; injection H; auto. }
        cbn [zsos fromMaybe]. rewrite Hb', IH2, Hb. reflexivity.
      + rewrite N by exact Hn. change (toZ (App e1 e2)) with (ZApp (toZ e1) (toZ e2)).
        assert (E : zsos betaZ (ZApp (toZ e1) (toZ e2)) = ZApp (zsos betaZ (toZ e1)) (zsos betaZ (toZ e2))).
        { destruct e1; [reflexivity|reflexivity| |reflexivity]. exfalso; eapply Hn; eauto. }
        rewrite E, IH1, IH2. destruct (S e1), (S e2); reflexivity.
  Qed.

  Fixpoint nloop (k : nat) (cur : Expr) : Expr :=
    match k with
    | O => cur
    | Datatypes.S k' => match S cur with Some n => nloop k' n | None => cur end
    end.

  Lemma zloop_toZ k e : zloop betaZ k (toZ e) = toZ (nloop k e).
  Proof.
    revert e; induction k as [|k IH]; intros e; [reflexivity|].
    simpl. rewrite zpstep_toZ. destruct (S e); simpl; auto.
  Qed.

  Lemma ms_nloop k e y : ms k S e = Some y -> nloop k e = y.
  Proof.
    revert e; induction k as [|k IH]; intros e; simpl; [discriminate|].
    destruct (S e); [apply IH|congruence].
  Qed.

  (* ---------- the simulating predicates (stlc_1..5), generically ---------- *)

  Definition first_step_breaks (e : ZExpr) (t : Typ) : bool :=
    match zpstep betaZ e with Some o => negb (same_typ (typ_of [] o) t) | None => false end.
  Definition iterate_breaks (e : ZExpr) (t : Typ) : bool :=
    negb (same_typ (typ_of [] (zloop betaZ 40 e)) t).
  Definition member_sim (e : ZExpr) : bool :=
    match typ_of [] e with
    | Some t => first_step_breaks e t || iterate_breaks e t
    | None => false
    end.

  Lemma same_typ_true o t : same_typ o t = true <-> o = Some t.
  Proof. destruct o; simpl; [destruct (tyeqb_spec t0 t); intuition congruence|intuition congruence]. Qed.

  Lemma mtc_same o t : mtc o t = match o with Some e => same_typ (getTyp [] e) t | None => true end.
  Proof.
    destruct o as [e|]; simpl; auto. destruct (getTyp [] e) as [u|]; simpl; auto.
    destruct (tyeqb_spec t u), (tyeqb_spec u t); congruence.
  Qed.

  (* BUG SOUNDNESS, conditional: the side condition is that the Rocq multistep reaches a normal
     form within its fuel (otherwise Rocq's MultiPreserve is vacuously true while the Rust loop
     still looks at the 40th term). *)
  Theorem sim_bug_fuel x : valid x -> member_sim (toZ x) = true -> ms 40 S x <> None ->
    single S x = Some false \/ multi (ms 40 S) x = Some false.
  Proof.
    intros [t Ht] Hm Hf. unfold member_sim, first_step_breaks, iterate_breaks in Hm.
    rewrite typ_of_toZ, Ht, zpstep_toZ, zloop_toZ, typ_of_toZ in Hm.
    unfold single, multi. rewrite Ht. apply orb_true_iff in Hm as [Hm|Hm].
    - left. f_equal. rewrite mtc_same. destruct (S x); simpl in Hm; [|discriminate].
      rewrite typ_of_toZ in Hm. destruct (same_typ (getTyp [] e) t); auto.
    - right. f_equal. rewrite mtc_same. destruct (ms 40 S x) as [y|] eqn:E; [|congruence].
      rewrite (ms_nloop _ _ _ E) in Hm. destruct (same_typ (getTyp [] y) t); auto.
  Qed.

  (* REFINED FIX SOUNDNESS *)
  Theorem sim_refined x : valid x -> member_sim (toZ x) = false ->
    alpha (S x) = alpha (Sf.pstep x).
  Proof.
    intros [t Ht] Hm. unfold member_sim, first_step_breaks in Hm.
    rewrite typ_of_toZ, Ht, zpstep_toZ in Hm. apply orb_false_iff in Hm as [Hm _].
    pose proof (is_pstep_none _ _ _ _ HS sf_is_pstep x) as Hn.
    unfold alpha. destruct (S x) as [y|] eqn:Ey, (Sf.pstep x) as [z|] eqn:Ez;
      try (exfalso; intuition congruence); simpl; auto.
    simpl in Hm. rewrite typ_of_toZ in Hm. apply negb_false_iff, same_typ_true in Hm.
    rewrite Hm, (sf_preserve x z [] t Ht Ez). reflexivity.
  Qed.

  (* MultiPreserve holds on Sb outside b (b includes MultiPreserve's own failure). *)
  Theorem sim_multi x : valid x -> member_sim (toZ x) = false -> multi (ms 40 S) x = Some true.
  Proof.
    intros [t Ht] Hm. unfold member_sim, iterate_breaks in Hm.
    rewrite typ_of_toZ, Ht, zloop_toZ, typ_of_toZ in Hm. apply orb_false_iff in Hm as [_ Hm].
    unfold multi. rewrite Ht. f_equal. rewrite mtc_same.
    destruct (ms 40 S x) as [y|] eqn:E; auto. rewrite (ms_nloop _ _ _ E) in Hm.
    apply negb_false_iff in Hm. exact Hm.
  Qed.

  (* step_retypes (stlc_7..10) implies SinglePreserve fails on Sb. *)
  Definition step_retypes (e : ZExpr) : bool := negb (otyeqb (typ_of [] (zsos betaZ e)) (typ_of [] e)).

  Theorem retypes_single x : valid x -> step_retypes (toZ x) = true -> single S x = Some false.
  Proof.
    intros [t Ht] H. unfold step_retypes in H. rewrite zsos_toZ, !typ_of_toZ, Ht in H.
    unfold single. rewrite Ht. f_equal. rewrite mtc_same.
    destruct (S x) as [y|]; simpl in H; [|rewrite Ht in H; simpl in H; rewrite tyeqb_refl in H; discriminate].
    destruct (getTyp [] y) as [u|]; simpl in *; auto.
    destruct (tyeqb_spec u t), (tyeqb_spec t u); simpl in *; congruence.
  Qed.

  Theorem not_retypes_alpha x : valid x -> step_retypes (toZ x) = false ->
    alpha (S x) = alpha (Sf.pstep x).
  Proof.
    intros [t Ht] H. unfold step_retypes in H. rewrite zsos_toZ, !typ_of_toZ, Ht in H.
    apply negb_false_iff in H.
    pose proof (is_pstep_none _ _ _ _ HS sf_is_pstep x) as Hn.
    unfold alpha. destruct (S x) as [y|] eqn:Ey, (Sf.pstep x) as [z|] eqn:Ez;
      try (exfalso; intuition congruence); simpl; auto.
    simpl in H. destruct (otyeqb_spec (getTyp [] y) (Some t)); [|discriminate].
    rewrite e, (sf_preserve x z [] t Ht Ez). reflexivity.
  Qed.
End Corr.

(* ---------- helpers several pred.rs share ---------- *)

(* shift_from (stlc_7..10) = shift_go (stlc_5): "adds d to the variables >= c" *)
Fixpoint shift_from (c d : Z) (e : ZExpr) : ZExpr :=
  match e with
  | ZVar i => if (i <? c)%Z then ZVar i else ZVar (i + d)
  | ZBool b => ZBool b
  | ZAbs t b => ZAbs t (shift_from (c + 1) d b)
  | ZApp f a => ZApp (shift_from c d f) (shift_from c d a)
  end.

(* subst (stlc_9, stlc_10): "The workload's substitution of s for index n (correct as written)" *)
Fixpoint zsubst (n : Z) (s e : ZExpr) : ZExpr :=
  match e with
  | ZVar i => if (i =? n)%Z then s else ZVar i
  | ZBool b => ZBool b
  | ZAbs t b => ZAbs t (zsubst (n + 1) (shift_from 0 1 s) b)
  | ZApp f a => ZApp (zsubst n s f) (zsubst n s a)
  end.

(* ---------- Rocq's correct shift vs Rust's ---------- *)

(* Var 0 occurs outside every binder of e *)
Fixpoint top0 (e : Expr) : bool :=
  match e with
  | Var n => Nat.eqb n 0
  | Bool _ => false
  | Abs _ _ => false
  | App f a => top0 f || top0 a
  end.

Lemma Zeqb_nat m n : (Z.of_nat m =? Z.of_nat n)%Z = Nat.eqb m n.
Proof. destruct (Z.eqb_spec (Z.of_nat m) (Z.of_nat n)), (Nat.eqb_spec m n); lia. Qed.

Lemma fgo_toZ_up e : forall k, toZ (fgo 1 (Z.of_nat k) e) = shift_from (Z.of_nat k) 1 (toZ e).
Proof.
  induction e as [n|b|t e IH|e1 IH1 e2 IH2]; intros k.
  - rewrite fgo_var, Nat2Z.id. simpl. destruct (Nat.ltb_spec n k), (Z.ltb_spec (Z.of_nat n) (Z.of_nat k)); try lia;
      simpl; f_equal; lia.
  - reflexivity.
  - rewrite fgo_abs, ZS. cbn [toZ shift_from]. rewrite IH. do 2 f_equal. lia.
  - rewrite fgo_app. simpl. rewrite IH1, IH2. reflexivity.
Qed.

Lemma fgo_toZ_down e : forall k, (0 < k \/ top0 e = false) ->
  toZ (fgo (-1) (Z.of_nat k) e) = shift_from (Z.of_nat k) (-1) (toZ e).
Proof.
  induction e as [n|b|t e IH|e1 IH1 e2 IH2]; intros k Hk.
  - rewrite fgo_var, Nat2Z.id. simpl in Hk |- *.
    destruct (Nat.ltb_spec n k), (Z.ltb_spec (Z.of_nat n) (Z.of_nat k)); try lia; simpl; auto.
    destruct Hk as [Hk|Hk]; [|apply Nat.eqb_neq in Hk]; f_equal; lia.
  - reflexivity.
  - rewrite fgo_abs, ZS. cbn [toZ shift_from]. rewrite IH by lia. do 2 f_equal. lia.
  - rewrite fgo_app. simpl in Hk |- *. rewrite IH1, IH2; auto;
      destruct Hk as [Hk|Hk]; auto; apply orb_false_iff in Hk; tauto.
Qed.

Lemma fgo_top0 s : top0 (fgo 1 0 s) = false.
Proof.
  induction s as [n|b|t e IH|e1 IH1 e2 IH2]; try reflexivity.
  - rewrite fgo_var. simpl. replace (Z.to_nat (Z.of_nat n + 1)) with (S n) by lia. reflexivity.
  - rewrite fgo_app. simpl. rewrite IH1, IH2. reflexivity.
Qed.

Lemma sf_toZ_shift1 s : toZ (Sf.shift 1 s) = shift_from 0 1 (toZ s).
Proof. rewrite sf_shift. apply (fgo_toZ_up s 0). Qed.

Lemma fgo_toZ_up0 s : toZ (fgo 1 0 s) = shift_from 0 1 (toZ s).
Proof. apply (fgo_toZ_up s 0). Qed.
Lemma fgo_toZ_down0 e : top0 e = false -> toZ (fgo (-1) 0 e) = shift_from 0 (-1) (toZ e).
Proof. intros H. apply (fgo_toZ_down e 0). auto. Qed.

(* zpstep on a Rocq term returns None exactly when the Rocq step does (both: no redex) *)
Lemma zpstep_none_toZ betaZ betaN S : IsPstep betaN S ->
  forall e, zpstep betaZ (toZ e) = None <-> S e = None.
Proof.
  intros (V & B & A & R & N).
  induction e as [n|b|t e IH|e1 IH1 e2 IH2].
  - rewrite V. simpl. tauto.
  - rewrite B. simpl. tauto.
  - rewrite A. simpl. destruct (zpstep betaZ (toZ e)), (S e); simpl in *; intuition congruence.
  - destruct (classic_abs e1) as [[t [b ->]]|Hn].
    + rewrite R. simpl. split; discriminate.
    + rewrite N by exact Hn. rewrite app_step_none.
      assert (E : zpstep betaZ (toZ (App e1 e2)) =
          match zpstep betaZ (toZ e1), zpstep betaZ (toZ e2) with
          | None, None => None
          | mf, ma => Some (ZApp (match mf with Some v => v | None => toZ e1 end)
                                 (match ma with Some v => v | None => toZ e2 end)) end).
      { destruct e1; [reflexivity|reflexivity| |reflexivity]. exfalso; eapply Hn; eauto. }
      rewrite E. destruct (zpstep betaZ (toZ e1)), (zpstep betaZ (toZ e2)); intuition congruence.
Qed.
