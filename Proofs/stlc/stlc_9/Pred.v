(* Translation of etna-stlc/stlc_9/check/src/pred.rs (mutant substTop_no_shift; hybrid).
   Conventions as in stlc_7/Pred.v; its `subst` is PredLib.zsubst (same text). *)
From Coq Require Import ZArith List Bool.
Import ListNotations.
From RE.stlc.gen Require Import Base.
From RE.stlc Require Import StlcLib PredLib.
Local Open Scope Z_scope.

Definition push (t : Typ) (c : list Typ) : list Typ := t :: c.

(* step_or_self's contraction: subst(0, &step_or_self(a), &step_or_self(e1)) *)
Definition beta (e2p e1p : ZExpr) : ZExpr := zsubst 0 e2p e1p.
Definition step_or_self := zsos beta.

Fixpoint body_bad (e : ZExpr) (d : Z) (c : list Typ) : bool :=
  match e with
  | ZVar i => (i - d >=? 1) && negb (otyeqb (lookup c (i - d)) (lookup c (i - d - 1)))
  | ZBool _ => false
  | ZAbs _ b => body_bad b (d + 1) c
  | ZApp f a => body_bad f d c || body_bad a d c
  end.

Fixpoint hits (e : ZExpr) (c : list Typ) : bool :=
  match e with
  | ZVar _ | ZBool _ => false
  | ZAbs t b => hits b (push t c)
  | ZApp f a =>
      match f with
      | ZAbs t e1 => body_bad (step_or_self e1) 0 c || hits e1 (push t c) || hits a c
      | _ => hits f c || hits a c
      end
  end.

Definition member (x : Expr) : bool := hits (toZ x) [] && step_retypes beta (toZ x).
