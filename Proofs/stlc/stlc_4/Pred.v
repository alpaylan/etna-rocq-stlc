(* Translation of etna-stlc/stlc_4/check/src/pred.rs (mutant shift_abs_no_incr; simulating
   predicate). Literal over ZExpr; shared pieces in PredLib (see stlc_1/Pred.v). *)
From Coq Require Import ZArith.
From RE.stlc.gen Require Import Base.
From RE.stlc Require Import StlcLib PredLib.

(* "The buggy shift: every index i >= 0 of e moved by d, bound ones included (the cutoff is 0
   at every depth); negative indices kept." *)
Fixpoint bshift (d : Z) (e : ZExpr) : ZExpr :=
  match e with
  | ZVar i => if (i <? 0)%Z then ZVar i else ZVar (i + d)
  | ZBool b => ZBool b
  | ZAbs t body => ZAbs t (bshift d body)
  | ZApp f a => ZApp (bshift d f) (bshift d a)
  end.

Fixpoint bsubst (n : Z) (s e : ZExpr) : ZExpr :=
  match e with
  | ZVar i => if (i =? n)%Z then s else ZVar i
  | ZBool b => ZBool b
  | ZAbs t body => ZAbs t (bsubst (n + 1) (bshift 1 s) body)
  | ZApp f a => ZApp (bsubst n s f) (bsubst n s a)
  end.

Definition bsubst_top (s e : ZExpr) : ZExpr := bshift (-1) (bsubst 0 (bshift 1 s) e).
Definition beta := bsubst_top.
Definition bstep := zpstep beta.
Definition member (x : Expr) : bool := member_sim beta (toZ x).
