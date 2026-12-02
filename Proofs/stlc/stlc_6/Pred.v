(* Translation of etna-stlc/stlc_6/check/src/pred.rs (mutant subst_var_none; structural
   predicate: no simulation of the step). Literal over ZExpr. *)
From Coq Require Import ZArith List Bool.
Import ListNotations.
From RE.stlc.gen Require Import Base.
From RE.stlc Require Import StlcLib PredLib.
Local Open Scope Z_scope.

Fixpoint bad_occ (e : ZExpr) (t : Typ) (j k : Z) (first : Typ) : bool :=
  match e with
  | ZVar i => (i =? j) && ((k =? 0) || negb (tyeqb first t))
  | ZBool _ => false
  | ZAbs ty body => if k =? 0 then bad_occ body t (j + 1) 1 ty else bad_occ body t (j + 1) (k + 1) first
  | ZApp f a =>
      match f with
      | ZAbs _ b1 => bad_occ b1 t (j + 1) k first
      | _ => bad_occ f t j k first || bad_occ a t j k first
      end
  end.

Fixpoint hits (e : ZExpr) : bool :=
  match e with
  | ZVar _ | ZBool _ => false
  | ZAbs _ body => hits body
  | ZApp f a =>
      match f with
      | ZAbs t b1 => bad_occ b1 t 0 0 t || hits b1
      | _ => hits f || hits a
      end
  end.

Definition member (x : Expr) : bool := hits (toZ x).
