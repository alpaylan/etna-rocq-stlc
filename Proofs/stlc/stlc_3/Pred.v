(* Translation of etna-stlc/stlc_3/check/src/pred.rs (mutant shift_var_leq; simulating
   predicate). Literal over ZExpr; shared pieces in PredLib (see stlc_1/Pred.v). *)
From Coq Require Import ZArith.
From RE.stlc.gen Require Import Base.
From RE.stlc Require Import StlcLib PredLib.

(* "The buggy shift: indices of e above the cutoff (i > c, c = binders crossed) moved by d;
   i <= c kept." *)
Fixpoint bshift_go (c d : Z) (e : ZExpr) : ZExpr :=
  match e with
  | ZVar i => if (i <=? c)%Z then ZVar i else ZVar (i + d)
  | ZBool b => ZBool b
  | ZAbs t body => ZAbs t (bshift_go (c + 1) d body)
  | ZApp f a => ZApp (bshift_go c d f) (bshift_go c d a)
  end.
Definition bshift (d : Z) (e : ZExpr) : ZExpr := bshift_go 0 d e.

(* "The workload's subst over the buggy shift" *)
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
