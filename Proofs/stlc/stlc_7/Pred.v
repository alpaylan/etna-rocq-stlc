(* Translation of etna-stlc/stlc_7/check/src/pred.rs (mutant subst_abs_no_shift; hybrid
   predicate: a structural `hits` plus `step_retypes`, which simulates the buggy step). Literal
   over ZExpr; Ctx = list Typ (push t c = t :: c); typ_of/lookup/shift_from from PredLib (same
   text); step_or_self is PredLib.zsos with this file's contraction. *)
From Coq Require Import ZArith List Bool.
Import ListNotations.
From RE.stlc.gen Require Import Base.
From RE.stlc Require Import StlcLib PredLib.
Local Open Scope Z_scope.

Definition push (t : Typ) (c : list Typ) : list Typ := t :: c.

(* "Where a free variable of the argument, m in the redex's outer context outer, lands when the
   buggy substitution copies the argument unshifted under k >= 1 binders inner of the body" *)
Definition retyped (m k : Z) (inner outer : list Typ) : bool :=
  let mp := if m + 1 >=? k then m else m + 1 in
  let got := if mp <? k then lookup inner mp else lookup outer (mp - k) in
  negb (otyeqb got (lookup outer m)).

Fixpoint arg_bad (a : ZExpr) (d k : Z) (inner outer : list Typ) : bool :=
  match a with
  | ZVar i => (i >=? d) && retyped (i - d) k inner outer
  | ZBool _ => false
  | ZAbs _ b => arg_bad b (d + 1) k inner outer
  | ZApp f x => arg_bad f d k inner outer || arg_bad x d k inner outer
  end.

Fixpoint body_bad (e : ZExpr) (j k : Z) (inner : list Typ) (a : ZExpr) (outer : list Typ) : bool :=
  match e with
  | ZVar i => (i =? j) && (k >=? 1) && arg_bad a 0 k inner outer
  | ZBool _ => false
  | ZAbs t b => body_bad b (j + 1) (k + 1) (push t inner) a outer
  | ZApp f x => body_bad f j k inner a outer || body_bad x j k inner a outer
  end.

(* "The buggy substitution: replaces Var(n) by s, not shifting s under binders." *)
Fixpoint subst_b (n : Z) (s e : ZExpr) : ZExpr :=
  match e with
  | ZVar i => if i =? n then s else ZVar i
  | ZBool b => ZBool b
  | ZAbs t b => ZAbs t (subst_b (n + 1) s b)
  | ZApp f a => ZApp (subst_b n s f) (subst_b n s a)
  end.

(* step_or_self's contraction: shift_from(0, -1, &subst_b(0, &shift_from(0, 1, &e2p), &e1p)) *)
Definition beta (e2p e1p : ZExpr) : ZExpr := shift_from 0 (-1) (subst_b 0 (shift_from 0 1 e2p) e1p).
Definition step_or_self := zsos beta.

Fixpoint mentions (e : ZExpr) (j : Z) : bool :=
  match e with
  | ZVar i => i =? j
  | ZBool _ => false
  | ZAbs _ b => mentions b (j + 1)
  | ZApp f a => mentions f j || mentions a j
  end.

Fixpoint hits (e : ZExpr) (c : list Typ) : bool :=
  match e with
  | ZVar _ | ZBool _ => false
  | ZAbs t b => hits b (push t c)
  | ZApp f a =>
      match f with
      | ZAbs t e1 =>
          let e1p := step_or_self e1 in
          let e2p := step_or_self a in
          body_bad e1p 0 0 [] e2p c || hits e1 (push t c) || (mentions e1p 0 && hits a c)
      | _ => hits f c || hits a c
      end
  end.

(* b(x) = hits(e, Nil) && step_retypes(e) *)
Definition member (x : Expr) : bool := hits (toZ x) [] && step_retypes beta (toZ x).
