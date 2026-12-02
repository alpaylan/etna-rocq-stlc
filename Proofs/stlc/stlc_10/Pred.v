(* Translation of etna-stlc/stlc_10/check/src/pred.rs (mutant substTop_no_shift_back; hybrid).
   Conventions as in stlc_7/Pred.v; its `subst` is PredLib.zsubst (same text). *)
From Coq Require Import ZArith List Bool.
Import ListNotations.
From RE.stlc.gen Require Import Base.
From RE.stlc Require Import StlcLib PredLib.
Local Open Scope Z_scope.

Definition push (t : Typ) (c : list Typ) : list Typ := t :: c.

(* step_or_self's contraction: subst(0, &shift_from(0, 1, &step_or_self(a)), &step_or_self(e1)) *)
Definition beta (e2p e1p : ZExpr) : ZExpr := zsubst 0 (shift_from 0 1 e2p) e1p.
Definition step_or_self := zsos beta.

Definition off_by_one (c : list Typ) (m : Z) : bool := negb (otyeqb (lookup c (m + 1)) (lookup c m)).

Fixpoint arg_bad (a : ZExpr) (d : Z) (c : list Typ) : bool :=
  match a with
  | ZVar i => (i - d >=? 0) && off_by_one c (i - d)
  | ZBool _ => false
  | ZAbs _ b => arg_bad b (d + 1) c
  | ZApp f x => arg_bad f d c || arg_bad x d c
  end.

Fixpoint body_bad (e : ZExpr) (d : Z) (c : list Typ) (a : ZExpr) : bool :=
  match e with
  | ZVar i => ((i - d >=? 1) && off_by_one c (i - d - 1)) || ((i =? d) && arg_bad a 0 c)
  | ZBool _ => false
  | ZAbs _ b => body_bad b (d + 1) c a
  | ZApp f x => body_bad f d c a || body_bad x d c a
  end.

Fixpoint hits (e : ZExpr) (c : list Typ) : bool :=
  match e with
  | ZVar _ | ZBool _ => false
  | ZAbs t b => hits b (push t c)
  | ZApp f a =>
      match f with
      | ZAbs t e1 => body_bad (step_or_self e1) 0 c (step_or_self a) || hits e1 (push t c) || hits a c
      | _ => hits f c || hits a c
      end
  end.

Definition member (x : Expr) : bool := hits (toZ x) [] && step_retypes beta (toZ x).
