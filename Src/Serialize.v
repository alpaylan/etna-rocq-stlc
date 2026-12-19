(* The textual format of a test case: the s-expressions of the `witnesses` in
   etna.toml, e.g. `(App (Abs TBool (Var 0)) (Bool #t))`. The `solve` runners
   print their counterexamples with these, and `Runners/Replay.v` reads them. *)

From QuickChick Require Import QuickChick.
From Coq Require Import String.

From STLC Require Import Impl.

Local Open Scope string_scope.

Fixpoint show_typ (t : Typ) : string :=
  match t with
  | TBool => "TBool"
  | TFun t1 t2 => "(TFun " ++ show_typ t1 ++ " " ++ show_typ t2 ++ ")"
  end.

Fixpoint show_expr (e : Expr) : string :=
  match e with
  | Var n => "(Var " ++ show n ++ ")"
  | Bool true => "(Bool #t)"
  | Bool false => "(Bool #f)"
  | Abs t e => "(Abs " ++ show_typ t ++ " " ++ show_expr e ++ ")"
  | App e1 e2 => "(App " ++ show_expr e1 ++ " " ++ show_expr e2 ++ ")"
  end.
