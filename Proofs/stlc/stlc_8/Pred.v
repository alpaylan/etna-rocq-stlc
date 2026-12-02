(* Translation of etna-stlc/stlc_8/check/src/pred.rs (mutant subst_abs_no_incr; hybrid).
   Conventions as in stlc_7/Pred.v. *)
From Coq Require Import ZArith List Bool.
Import ListNotations.
From RE.stlc.gen Require Import Base.
From RE.stlc Require Import StlcLib PredLib.
Local Open Scope Z_scope.

(* "The buggy substitution: under a binder it keeps replacing index n (not n + 1)." *)
Fixpoint subst_b (n : Z) (s e : ZExpr) : ZExpr :=
  match e with
  | ZVar i => if i =? n then s else ZVar i
  | ZBool b => ZBool b
  | ZAbs t b => ZAbs t (subst_b n (shift_from 0 1 s) b)
  | ZApp f a => ZApp (subst_b n s f) (subst_b n s a)
  end.

Definition beta (e2p e1p : ZExpr) : ZExpr := shift_from 0 (-1) (subst_b 0 (shift_from 0 1 e2p) e1p).
Definition step_or_self := zsos beta.

Fixpoint body_bad (e : ZExpr) (t : Typ) (j k : Z) (first last : Typ) : bool :=
  match e with
  | ZVar i => (k >=? 1) && (((i =? j) && negb (tyeqb first t)) || ((i =? 0) && negb (tyeqb last t)))
  | ZBool _ => false
  | ZAbs ty b =>
      if k =? 0 then body_bad b t (j + 1) 1 ty ty else body_bad b t (j + 1) (k + 1) first ty
  | ZApp f a => body_bad f t j k first last || body_bad a t j k first last
  end.

Fixpoint hits (e : ZExpr) : bool :=
  match e with
  | ZVar _ | ZBool _ => false
  | ZAbs _ b => hits b
  | ZApp f a =>
      match f with
      | ZAbs t e1 => body_bad (step_or_self e1) t 0 0 t t || hits e1 || hits a
      | _ => hits f || hits a
      end
  end.

Definition member (x : Expr) : bool := hits (toZ x) && step_retypes beta (toZ x).
