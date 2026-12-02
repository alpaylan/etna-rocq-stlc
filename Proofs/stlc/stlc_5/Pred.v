(* Translation of etna-stlc/stlc_5/check/src/pred.rs (mutant subst_var_all; simulating
   predicate). Literal over ZExpr; shared pieces in PredLib (see stlc_1/Pred.v). Its shift_go
   is PredLib.shift_from (same text). *)
From Coq Require Import ZArith.
From RE.stlc.gen Require Import Base.
From RE.stlc Require Import StlcLib PredLib.

(* "The (correct) shift: indices i >= c of e (c = binders crossed) moved by d." *)
Definition shift_go := shift_from.
Definition bshift (d : Z) (e : ZExpr) : ZExpr := shift_go 0 d e.

(* "The buggy subst: every variable occurrence of e (whatever its index) becomes s, lifted
   once per binder crossed." *)
Fixpoint bsubst (n : Z) (s e : ZExpr) : ZExpr :=
  match e with
  | ZVar _ => s
  | ZBool b => ZBool b
  | ZAbs t body => ZAbs t (bsubst (n + 1) (bshift 1 s) body)
  | ZApp f a => ZApp (bsubst n s f) (bsubst n s a)
  end.

Definition bsubst_top (s e : ZExpr) : ZExpr := bshift (-1) (bsubst 0 (bshift 1 s) e).
Definition beta := bsubst_top.
Definition bstep := zpstep beta.
Definition member (x : Expr) : bool := member_sim beta (toZ x).
