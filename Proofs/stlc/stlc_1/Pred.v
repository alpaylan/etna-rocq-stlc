(* Translation of etna-stlc/stlc_1/check/src/pred.rs (mutant shift_var_none; simulating
   predicate). Literal, over ZExpr (Rust's i32-indexed Expr); the input x is seen as toZ x.
   Shared pieces are in PredLib: typ_of/lookup (identical in every pred.rs), the bstep skeleton
   (zpstep, with this file's contraction), first_step_breaks / iterate_breaks / member
   (member_sim; identical text in stlc_1..5 modulo bstep). generate() is not translated (the
   claims do not use it). *)
From Coq Require Import ZArith.
From RE.stlc.gen Require Import Base.
From RE.stlc Require Import StlcLib PredLib.

(* "The buggy substitution of s for index n in e: index n becomes s (never lifted), every other
   index is kept as is (never decremented)." *)
Fixpoint bsubst (n : Z) (s e : ZExpr) : ZExpr :=
  match e with
  | ZVar i => if (i =? n)%Z then s else ZVar i
  | ZBool b => ZBool b
  | ZAbs t body => ZAbs t (bsubst (n + 1) s body)
  | ZApp f a => ZApp (bsubst n s f) (bsubst n s a)
  end.

(* bstep's contraction: `Some(bsubst(0, &ap, &bp))` *)
Definition beta (ap bp : ZExpr) : ZExpr := bsubst 0 ap bp.
Definition bstep := zpstep beta.

(* b(x) = typ_of([], e) = Some t && (first_step_breaks(e, t) || iterate_breaks(e, t)) *)
Definition member (x : Expr) : bool := member_sim beta (toZ x).
