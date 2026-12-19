 
From QuickChick Require Import QuickChick. Import QcNotation.

From STLC Require Import Impl Spec BespokeGeneration Serialize.

(* Counterexamples are printed as replayable cases (see Serialize.v). *)
#[local] Instance show_expr_case : Show Expr := {| show := show_expr |}.

Definition test_prop_SinglePreserve :=
  forAllMaybe gSized (fun (e: Expr) =>
    prop_SinglePreserve e).

(*! QuickChick test_prop_SinglePreserve. *)
  
Definition test_prop_MultiPreserve :=
  forAllMaybe gSized (fun (e: Expr) =>
    prop_MultiPreserve e).
  
(*! QuickChick test_prop_MultiPreserve. *)