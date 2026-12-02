(* Shared lemmas for the STLC claims: getTyp equations, and type preservation for the correct
   step Sf.pstep (once, generically), its multistep, and fix correctness (P on Sf). *)
From Coq Require Import List Arith Lia Bool ZArith.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.stlc.gen Require Import Base.
From RE.stlc.gen Require Sf SpecSf.
Local Open Scope list_scope.

(* ---------- typing equations ---------- *)

Lemma tydec_true (a b : Typ) : (a = b)? = true <-> a = b.
Proof. destruct (dec_type a b) as [[H|H]]; simpl; split; congruence. Qed.

Definition tyeqb (a b : Typ) : bool := (a = b)?.

Lemma tyeqb_refl a : tyeqb a a = true.
Proof. apply tydec_true; reflexivity. Qed.

Lemma tyeqb_spec a b : reflect (a = b) (tyeqb a b).
Proof. unfold tyeqb. destruct ((a = b)?) eqn:E; constructor.
  - apply tydec_true; auto.
  - intro H. apply tydec_true in H. congruence. Qed.

Definition appT (o1 o2 : option Typ) : option Typ :=
  match o1, o2 with
  | Some (TFun a b), Some c => if tyeqb a c then Some b else None
  | _, _ => None
  end.

Lemma getTyp_var ctx n : getTyp ctx (Var n) = nth_error ctx n.
Proof. reflexivity. Qed.
Lemma getTyp_bool ctx b : getTyp ctx (Bool b) = Some TBool.
Proof. reflexivity. Qed.
Lemma getTyp_abs ctx t e : getTyp ctx (Abs t e) = option_map (TFun t) (getTyp (t :: ctx) e).
Proof. simpl. destruct (getTyp (t :: ctx) e); reflexivity. Qed.
Lemma getTyp_app ctx e1 e2 : getTyp ctx (App e1 e2) = appT (getTyp ctx e1) (getTyp ctx e2).
Proof.
  simpl. destruct (getTyp ctx e1) as [[|a b]|]; simpl; try reflexivity;
  destruct (getTyp ctx e2); reflexivity.
Qed.

Lemma option_map_TFun_inj t o1 o2 : option_map (TFun t) o1 = option_map (TFun t) o2 -> o1 = o2.
Proof. destruct o1, o2; simpl; congruence. Qed.

Lemma getTyp_abs_some ctx t e T :
  getTyp ctx (Abs t e) = Some T -> exists U, T = TFun t U /\ getTyp (t :: ctx) e = Some U.
Proof. rewrite getTyp_abs. destruct (getTyp (t :: ctx) e); simpl; [|discriminate]. intros [=<-]. eauto. Qed.

Lemma appT_some o1 o2 T :
  appT o1 o2 = Some T -> exists A, o1 = Some (TFun A T) /\ o2 = Some A.
Proof.
  destruct o1 as [[|a b]|], o2; simpl; try discriminate.
  destruct (tyeqb_spec a t); [|discriminate]. intros [=<-]. subst. eauto.
Qed.

Definition fromMaybe {A} (a : A) (o : option A) : A := match o with Some v => v | None => a end.

(* ---------- the correct shift, with its inner fix named ---------- *)

Definition fgo (d : Z) :=
  fix go (c: Z) (e: Expr) :=
        match e with
        | Var n =>
            if n <? Z.to_nat c then Var n
            else Var (Z.to_nat ((Z.of_nat n) + d))
        | Bool b => Bool b
        | Abs t e => Abs t (go (1 + c)%Z e)
        | (App e1 e2) => App (go c e1) (go c e2)
        end.

Lemma sf_shift d e : Sf.shift d e = fgo d 0 e.
Proof. reflexivity. Qed.

Lemma fgo_var d c n : fgo d c (Var n) = if n <? Z.to_nat c then Var n else Var (Z.to_nat (Z.of_nat n + d)).
Proof. reflexivity. Qed.
Lemma fgo_abs d c t e : fgo d c (Abs t e) = Abs t (fgo d (1 + c) e).
Proof. reflexivity. Qed.
Lemma fgo_app d c e1 e2 : fgo d c (App e1 e2) = App (fgo d c e1) (fgo d c e2).
Proof. reflexivity. Qed.

Lemma ZS k : (1 + Z.of_nat k)%Z = Z.of_nat (S k).
Proof. lia. Qed.

(* "Var j (counted at the top of e) does not occur in e" *)
Fixpoint NoOcc (j : nat) (e : Expr) : Prop :=
  match e with
  | Var i => i <> j
  | Bool _ => True
  | Abs _ b => NoOcc (S j) b
  | App f a => NoOcc j f /\ NoOcc j a
  end.

(* weakening: lifting by 1 at cutoff |D| inserts T at position |D| *)
Lemma fgo_weaken e : forall D G T,
  getTyp (D ++ T :: G)%list (fgo 1 (Z.of_nat (List.length D)) e) = getTyp (D ++ G)%list e.
Proof.
  induction e as [n|b|t e IH|e1 IH1 e2 IH2]; intros D G T.
  - rewrite fgo_var, Nat2Z.id. destruct (Nat.ltb_spec n (List.length D)).
    + rewrite !getTyp_var, !nth_error_app1 by lia. reflexivity.
    + replace (Z.to_nat (Z.of_nat n + 1)) with (S n) by lia.
      rewrite !getTyp_var, !nth_error_app2 by lia.
      replace (S n - List.length D) with (S (n - List.length D)) by lia. reflexivity.
  - reflexivity.
  - rewrite fgo_abs, !getTyp_abs, ZS. f_equal. apply (IH (t :: D)).
  - rewrite fgo_app, !getTyp_app, IH1, IH2. reflexivity.
Qed.

Lemma shift1_typ ctx T s : getTyp (T :: ctx) (Sf.shift 1 s) = getTyp ctx s.
Proof. rewrite sf_shift. apply (fgo_weaken s [] ctx T). Qed.

Lemma shift1_typ' ctx T s : getTyp (T :: ctx) (fgo 1 0 s) = getTyp ctx s.
Proof. apply (fgo_weaken s [] ctx T). Qed.

Lemma fgo_noocc_cut e : forall k, NoOcc k (fgo 1 (Z.of_nat k) e).
Proof.
  induction e as [n|b|t e IH|e1 IH1 e2 IH2]; intros k.
  - rewrite fgo_var, Nat2Z.id. destruct (Nat.ltb_spec n k); simpl; lia.
  - exact I.
  - rewrite fgo_abs, ZS. apply IH.
  - rewrite fgo_app. simpl. auto.
Qed.

Lemma fgo_noocc_up e : forall k j, k <= j -> NoOcc j e -> NoOcc (S j) (fgo 1 (Z.of_nat k) e).
Proof.
  induction e as [n|b|t e IH|e1 IH1 e2 IH2]; intros k j Hk H; simpl in H.
  - rewrite fgo_var, Nat2Z.id. destruct (Nat.ltb_spec n k); simpl; lia.
  - exact I.
  - rewrite fgo_abs, ZS. apply IH; auto. lia.
  - rewrite fgo_app. simpl. destruct H; split; auto.
Qed.

Lemma sf_subst_noocc e : forall c s, NoOcc c s -> NoOcc c (Sf.subst c s e).
Proof.
  induction e as [n|b|t e IH|e1 IH1 e2 IH2]; intros c s H; simpl.
  - destruct (Nat.eqb_spec n c); simpl; auto.
  - exact I.
  - rewrite Nat.add_1_r. apply IH. rewrite sf_shift. apply (fgo_noocc_up s 0); auto. lia.
  - split; auto.
Qed.

(* strengthening: lowering by 1 at cutoff |D| removes position |D| when Var |D| is absent *)
Lemma fgo_strengthen e : forall D G T, NoOcc (List.length D) e ->
  getTyp (D ++ G)%list (fgo (-1) (Z.of_nat (List.length D)) e) = getTyp (D ++ T :: G)%list e.
Proof.
  induction e as [n|b|t e IH|e1 IH1 e2 IH2]; intros D G T H; simpl NoOcc in H.
  - rewrite fgo_var, Nat2Z.id. destruct (Nat.ltb_spec n (List.length D)).
    + rewrite !getTyp_var, !nth_error_app1 by lia. reflexivity.
    + replace (Z.to_nat (Z.of_nat n + -1)) with (n - 1) by lia.
      rewrite !getTyp_var, !nth_error_app2 by lia.
      replace (n - List.length D) with (S (n - 1 - List.length D)) by lia. reflexivity.
  - reflexivity.
  - rewrite fgo_abs, !getTyp_abs, ZS. f_equal. apply (IH (t :: D)). exact H.
  - destruct H. rewrite fgo_app, !getTyp_app, (IH1 D G T), (IH2 D G T) by auto. reflexivity.
Qed.

Lemma sf_subst_typ e : forall ctx n s T, nth_error ctx n = Some T -> getTyp ctx s = Some T ->
  getTyp ctx (Sf.subst n s e) = getTyp ctx e.
Proof.
  induction e as [m|b|t e IH|e1 IH1 e2 IH2]; intros ctx n s T Hn Hs; simpl Sf.subst.
  - destruct (Nat.eqb_spec m n); subst; [rewrite getTyp_var; congruence|reflexivity].
  - reflexivity.
  - rewrite !getTyp_abs. f_equal. apply (IH _ _ _ T); [simpl; rewrite Nat.add_1_r; auto|].
    rewrite shift1_typ. auto.
  - rewrite !getTyp_app. erewrite IH1, IH2 by eauto. reflexivity.
Qed.

Lemma sf_substTop_typ ctx s e T : getTyp ctx s = Some T ->
  getTyp ctx (Sf.substTop s e) = getTyp (T :: ctx) e.
Proof.
  intros Hs. unfold Sf.substTop. rewrite sf_shift.
  rewrite (fgo_strengthen _ [] ctx T).
  - apply (sf_subst_typ _ _ 0 _ T); [reflexivity|]. simpl app. rewrite shift1_typ. auto.
  - apply sf_subst_noocc. rewrite sf_shift. apply (fgo_noocc_cut s 0).
Qed.

(* ---------- type preservation for Sf ---------- *)

Lemma classic_abs e : {t & {b | e = Abs t b}} + (forall t b, e <> Abs t b).
Proof. destruct e; try (right; intros; discriminate). left. eauto. Qed.

Lemma sf_pstep_none_abs t e : Sf.pstep (Abs t e) = option_map (Abs t) (Sf.pstep e).
Proof. simpl. destruct (Sf.pstep e); reflexivity. Qed.

Definition app_step (f a : Expr) (m1 m2 : option Expr) : option Expr :=
  match m1 with
  | Some x => Some (App x (fromMaybe a m2))
  | None => match m2 with Some y => Some (App f y) | None => None end
  end.

Lemma sf_pstep_app_nonabs e1 e2 : (forall t b, e1 <> Abs t b) ->
  Sf.pstep (App e1 e2) = app_step e1 e2 (Sf.pstep e1) (Sf.pstep e2).
Proof. intros H. destruct e1; try reflexivity. exfalso. eapply H; eauto. Qed.

Lemma sf_pstep_redex t e1 e2 :
  Sf.pstep (App (Abs t e1) e2) = Some (Sf.substTop (fromMaybe e2 (Sf.pstep e2)) (fromMaybe e1 (Sf.pstep e1))).
Proof. reflexivity. Qed.

Lemma app_step_typ ctx f a m1 m2 :
  getTyp ctx (fromMaybe f m1) = getTyp ctx f -> getTyp ctx (fromMaybe a m2) = getTyp ctx a ->
  getTyp ctx (fromMaybe (App f a) (app_step f a m1 m2)) = getTyp ctx (App f a).
Proof.
  intros H1 H2. destruct m1, m2; cbn [app_step fromMaybe] in *; try reflexivity;
    rewrite !getTyp_app; congruence.
Qed.

Lemma abs_step_typ ctx t e m :
  getTyp (t :: ctx) (fromMaybe e m) = getTyp (t :: ctx) e ->
  getTyp ctx (fromMaybe (Abs t e) (option_map (Abs t) m)) = getTyp ctx (Abs t e).
Proof. intros H. destruct m; cbn [fromMaybe option_map] in *; [rewrite !getTyp_abs; congruence|reflexivity]. Qed.

Theorem sf_preserve_fm e : forall ctx T, getTyp ctx e = Some T ->
  getTyp ctx (fromMaybe e (Sf.pstep e)) = Some T.
Proof.
  induction e as [n|b|t e IH|e1 IH1 e2 IH2]; intros ctx T H.
  - exact H.
  - exact H.
  - rewrite sf_pstep_none_abs. destruct (getTyp_abs_some _ _ _ _ H) as [U [-> HU]].
    rewrite abs_step_typ; [exact H|]. rewrite (IH _ _ HU), HU. reflexivity.
  - rewrite getTyp_app in H. destruct (appT_some _ _ _ H) as [A [H1 H2]].
    specialize (IH2 _ _ H2). specialize (IH1 _ _ H1).
    destruct (classic_abs e1) as [[t [b ->]]|Hn].
    + rewrite sf_pstep_redex. cbn [fromMaybe]. rewrite (sf_substTop_typ _ _ _ A IH2).
      rewrite sf_pstep_none_abs in IH1. destruct (getTyp_abs_some _ _ _ _ H1) as [U [[= <- <-] HU]].
      destruct (Sf.pstep b) as [b'|]; cbn [fromMaybe option_map] in *; [|exact HU].
      destruct (getTyp_abs_some _ _ _ _ IH1) as [U' [[= <-] HU']]. exact HU'.
    + rewrite sf_pstep_app_nonabs by exact Hn. rewrite app_step_typ; [rewrite getTyp_app; exact H| |]; congruence.
Qed.

Theorem sf_preserve e e' ctx T : getTyp ctx e = Some T -> Sf.pstep e = Some e' -> getTyp ctx e' = Some T.
Proof. intros H He. pose proof (sf_preserve_fm e ctx T H) as G. rewrite He in G. exact G. Qed.

Theorem sf_multistep_preserve n : forall e ctx T, getTyp ctx e = Some T ->
  match Sf.multistep n Sf.pstep e with Some e' => getTyp ctx e' = Some T | None => True end.
Proof.
  induction n as [|n IH]; intros e ctx T H; simpl; auto.
  destruct (Sf.pstep e) eqn:E; auto. apply IH. eapply sf_preserve; eauto.
Qed.

(* ---------- the properties, unfolded ---------- *)

Definition mtc (o : option Expr) (t : Typ) : bool :=
  match o with Some e' => match getTyp [] e' with Some t' => tyeqb t t' | None => false end | None => true end.

(* SinglePreserve, generically in the step S (Spec.v's body with pstep := S) *)
Definition single (S : Expr -> option Expr) (e : Expr) : option bool :=
  match getTyp [] e with Some t => Some (mtc (S e) t) | None => None end.
Definition multi (M : Expr -> option Expr) (e : Expr) : option bool :=
  match getTyp [] e with Some t => Some (mtc (M e) t) | None => None end.

Lemma sf_single e : SpecSf.prop_SinglePreserve e = single Sf.pstep e.
Proof. unfold SpecSf.prop_SinglePreserve, SpecSf.mt, single. simpl. destruct (getTyp [] e); reflexivity. Qed.
Lemma sf_multi e : SpecSf.prop_MultiPreserve e = multi (Sf.multistep 40 Sf.pstep) e.
Proof. unfold SpecSf.prop_MultiPreserve, SpecSf.mt, multi. simpl. destruct (getTyp [] e); reflexivity. Qed.

Lemma mtc_true o t : mtc o t = true <-> (forall e', o = Some e' -> getTyp [] e' = Some t).
Proof.
  destruct o as [e'|]; simpl; [|split; [discriminate|auto]].
  destruct (getTyp [] e') as [u|] eqn:E.
  - split; [intros H; destruct (tyeqb_spec t u); [subst|discriminate]; intros ? [=<-]; auto|].
    intros H. rewrite (H e' eq_refl) in E. injection E as ->. apply tyeqb_refl.
  - split; [discriminate|]. intros H. rewrite (H e' eq_refl) in E. discriminate.
Qed.

Definition valid (e : Expr) : Prop := exists t, getTyp [] e = Some t.

(* FIX CORRECTNESS, generic: every valid input satisfies both properties on Sf. *)
Theorem sf_correct e : valid e ->
  SpecSf.prop_SinglePreserve e = Some true /\ SpecSf.prop_MultiPreserve e = Some true.
Proof.
  intros [t Ht]. rewrite sf_single, sf_multi. unfold single, multi. rewrite Ht. split; f_equal.
  - apply mtc_true. intros e' He. eapply sf_preserve; eauto.
  - apply mtc_true. intros e' He. pose proof (sf_multistep_preserve 40 e [] t Ht) as G.
    rewrite He in G. exact G.
Qed.

(* ---------- an abstract pstep: the workload's pstep skeleton with contraction beta ---------- *)

(* beta s e: the contraction of (Abs _ e) applied to s (substTop s e in the workload). *)
Definition IsPstep (beta : Expr -> Expr -> Expr) (S : Expr -> option Expr) : Prop :=
  (forall n, S (Var n) = None) /\ (forall b, S (Bool b) = None) /\
  (forall t e, S (Abs t e) = option_map (Abs t) (S e)) /\
  (forall t e1 e2, S (App (Abs t e1) e2) = Some (beta (fromMaybe e2 (S e2)) (fromMaybe e1 (S e1)))) /\
  (forall e1 e2, (forall t b, e1 <> Abs t b) -> S (App e1 e2) = app_step e1 e2 (S e1) (S e2)).

Ltac prove_is_pstep S :=
  refine (conj (fun _ => eq_refl) (conj (fun _ => eq_refl) (conj _ (conj (fun _ _ _ => eq_refl) _))));
  [intros ?t ?e; simpl; destruct (S e); reflexivity
  |intros ?e1 ?e2 ?H; destruct e1; try reflexivity; exfalso; eapply H; eauto].

Lemma sf_is_pstep : IsPstep Sf.substTop Sf.pstep.
Proof. prove_is_pstep Sf.pstep. Qed.

Lemma app_step_none f a m1 m2 : app_step f a m1 m2 = None <-> m1 = None /\ m2 = None.
Proof. destruct m1, m2; simpl; intuition congruence. Qed.

Lemma is_pstep_none b1 S1 b2 S2 : IsPstep b1 S1 -> IsPstep b2 S2 ->
  forall e, S1 e = None <-> S2 e = None.
Proof.
  intros (V1 & B1 & A1 & R1 & N1) (V2 & B2 & A2 & R2 & N2).
  induction e as [n|b|t e IH|e1 IH1 e2 IH2].
  - rewrite V1, V2. tauto.
  - rewrite B1, B2. tauto.
  - rewrite A1, A2. destruct (S1 e), (S2 e); simpl; intuition congruence.
  - destruct (classic_abs e1) as [[t [b ->]]|Hn].
    + rewrite R1, R2. split; discriminate.
    + rewrite N1, N2 by exact Hn. rewrite !app_step_none. tauto.
Qed.

(* ---------- the workload's multistep, generically ---------- *)

Fixpoint ms (f: nat) (step: (Expr -> option Expr)) (e: Expr) : option Expr :=
    match f with
    | O => None
    | S f' =>
        match step e with
        | None => Some e
        | Some e' => ms f' step e'
        end
    end.

Lemma sf_ms : Sf.multistep = ms.
Proof. reflexivity. Qed.

(* The inputs S is called on by ms n S e (MultiPreserve's S calls, in order). *)
Fixpoint calls (n : nat) (S : Expr -> option Expr) (e : Expr) : list Expr :=
  match n with
  | O => []
  | Datatypes.S n' => e :: match S e with Some e' => calls n' S e' | None => [] end
  end.

Definition alpha (o : option Expr) : option (option Typ) := option_map (getTyp []) o.

(* SinglePreserve factors through alpha: single S x = P1 (mt x) (alpha (S x)). *)
Definition P1 (mtx : option Typ) (a : option (option Typ)) : option bool :=
  match mtx with
  | None => None
  | Some t => Some (match a with None => true | Some (Some u) => tyeqb t u | Some None => false end)
  end.

Theorem single_factor S x : single S x = P1 (getTyp [] x) (alpha (S x)).
Proof. unfold single, P1, alpha, mtc. destruct (getTyp [] x), (S x); simpl; auto. Qed.

(* MultiPreserve factors through the alphas of ALL its S calls (not through alpha (S x)). *)
Definition atrace (n : nat) (S : Expr -> option Expr) (x : Expr) : list (option (option Typ)) :=
  map (fun y => alpha (S y)) (calls n S x).

Fixpoint Q (prev : bool) (t : Typ) (l : list (option (option Typ))) : bool :=
  match l with
  | [] => true
  | None :: _ => prev
  | Some a :: r => Q (match a with Some u => tyeqb t u | None => false end) t r
  end.

Lemma multi_factor_gen S t n : forall y,
  mtc (ms n S y) t = Q (mtc (Some y) t) t (atrace n S y).
Proof.
  induction n as [|n IH]; intros y; [reflexivity|].
  unfold atrace in *. simpl. destruct (S y) as [y'|] eqn:E; simpl; [|reflexivity].
  rewrite IH. reflexivity.
Qed.

Theorem multi_factor S x t : getTyp [] x = Some t ->
  multi (ms 40 S) x = Some (Q true t (atrace 40 S x)).
Proof.
  intros H. unfold multi. rewrite H. f_equal. rewrite multi_factor_gen. f_equal.
  simpl. rewrite H. apply tyeqb_refl.
Qed.

(* REFINED FIX SOUNDNESS at every S call covers MultiPreserve: if refined fix soundness holds
   for b (on valid inputs), and every input MultiPreserve passes to Sb is outside b, then
   MultiPreserve holds on Sb (as it does on Sf). *)
Theorem refined_covers_multi (S : Expr -> option Expr) (b : Expr -> bool) :
  (forall y, valid y -> b y = false -> alpha (S y) = alpha (Sf.pstep y)) ->
  forall x, valid x -> (forall y, In y (calls 40 S x) -> b y = false) ->
  multi (ms 40 S) x = Some true.
Proof.
  intros Href x [t Ht] Hall. unfold multi. rewrite Ht. f_equal.
  assert (G : forall n y, getTyp [] y = Some t -> (forall z, In z (calls n S y) -> b z = false) ->
            mtc (ms n S y) t = true).
  { induction n as [|n IH]; intros y Hy Hc; [reflexivity|].
    simpl in Hc |- *. assert (by_ : b y = false) by (apply Hc; auto).
    pose proof (Href y (ex_intro _ t Hy) by_) as A. unfold alpha in A.
    destruct (S y) as [y'|] eqn:E.
    - apply IH; [|intros z Hz; apply Hc; auto].
      destruct (Sf.pstep y) as [y''|] eqn:F; simpl in A; [|discriminate].
      injection A as A. rewrite A. eapply sf_preserve; eauto.
    - simpl. rewrite Hy. apply tyeqb_refl. }
  apply G; auto.
Qed.

Lemma valid_dec e : {valid e} + {~ valid e}.
Proof. destruct (getTyp [] e) eqn:E; [left; eexists; eauto|right; intros [t H]; congruence]. Qed.

(* If the step of x keeps x's type, alpha agrees with Sf's (for any pstep-shaped S). *)
Lemma fm_alpha beta S x t : IsPstep beta S -> getTyp [] x = Some t ->
  getTyp [] (fromMaybe x (S x)) = Some t -> alpha (S x) = alpha (Sf.pstep x).
Proof.
  intros HS Ht H. pose proof (is_pstep_none _ _ _ _ HS sf_is_pstep x) as Hn.
  unfold alpha. destruct (S x) as [y|] eqn:Ey, (Sf.pstep x) as [z|] eqn:Ez;
    try (exfalso; intuition congruence); simpl in *; auto.
  rewrite H, (sf_preserve x z [] t Ht Ez). reflexivity.
Qed.

(* The induction skeleton for "the buggy step keeps the type outside b": given the redex case,
   the step of every e keeps e's type (in any context c with property Inv on subterms). *)
Section StepTyp.
  Variable beta : Expr -> Expr -> Expr.
  Variable S : Expr -> option Expr.
  Hypothesis HS : IsPstep beta S.
  Variable ok : Expr -> list Typ -> bool.  (* "¬hits", on the Rocq term *)
  Hypothesis ok_abs : forall t e c, ok (Abs t e) c = ok e (t :: c).
  Hypothesis ok_app : forall e1 e2 c, (forall t b, e1 <> Abs t b) -> ok (App e1 e2) c = ok e1 c && ok e2 c.
  (* the redex case, assuming the stepped body/argument keep their types (when ok) *)
  Hypothesis ok_redex : forall t e1 e2 c U,
    ok (App (Abs t e1) e2) c = true ->
    getTyp (t :: c) e1 = Some U -> getTyp c e2 = Some t ->
    (ok e1 (t :: c) = true -> getTyp (t :: c) (fromMaybe e1 (S e1)) = Some U) ->
    (forall T, ok e2 c = true -> getTyp c e2 = Some T -> getTyp c (fromMaybe e2 (S e2)) = Some T) ->
    getTyp c (beta (fromMaybe e2 (S e2)) (fromMaybe e1 (S e1))) = Some U.

  Theorem step_keeps_typ e : forall c T, getTyp c e = Some T -> ok e c = true ->
    getTyp c (fromMaybe e (S e)) = Some T.
  Proof.
    destruct HS as (V & B & A & R & N).
    induction e as [n|b|t e IH|e1 IH1 e2 IH2]; intros c T H Hok.
    - rewrite V. exact H.
    - rewrite B. exact H.
    - rewrite A. destruct (getTyp_abs_some _ _ _ _ H) as [U [-> HU]].
      rewrite ok_abs in Hok. rewrite abs_step_typ; [exact H|]. rewrite (IH _ _ HU Hok), HU. reflexivity.
    - rewrite getTyp_app in H. destruct (appT_some _ _ _ H) as [A0 [H1 H2]].
      destruct (classic_abs e1) as [[t [b ->]]|Hn].
      + rewrite R. cbn [fromMaybe].
        destruct (getTyp_abs_some _ _ _ _ H1) as [U [EU HU]]. injection EU as Et EU. subst t. subst U.
        apply (ok_redex _ b e2 c T Hok HU H2).
        * intros Hb. specialize (IH1 c _ H1). rewrite ok_abs in IH1. specialize (IH1 Hb).
          rewrite A in IH1. destruct (S b) as [b'|]; cbn [fromMaybe option_map] in *; [|exact HU].
          destruct (getTyp_abs_some _ _ _ _ IH1) as [U' [[= <-] HU']]. exact HU'.
        * intros T' Ho He. apply IH2; auto.
      + rewrite N by exact Hn. rewrite ok_app in Hok by exact Hn. apply andb_true_iff in Hok as [Ho1 Ho2].
        rewrite app_step_typ; [rewrite getTyp_app; exact H| |].
        * rewrite (IH1 _ _ H1 Ho1), H1. reflexivity.
        * rewrite (IH2 _ _ H2 Ho2), H2. reflexivity.
  Qed.
End StepTyp.
