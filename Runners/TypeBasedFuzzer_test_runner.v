From QuickChick Require Import QuickChick.

Set Warnings "-extraction-opaque-accessed,-extraction".

From STLC Require Import TypeBasedFuzzer.

Axiom num_tests : nat. 
Extract Constant num_tests => "max_int".

Definition qctest_test_prop_SinglePreserve := (fun _ : unit => print_extracted_coq_string ("{" ++ show (withTime (fun tt => (test_prop_SinglePreserve_fuzzer tt))) ++ "}")).
Definition qctest_test_prop_MultiPreserve := (fun _ : unit => print_extracted_coq_string ("{" ++ show (withTime (fun tt => (test_prop_MultiPreserve_fuzzer tt))) ++ "}")).

Parameter OCamlString : Type.
Extract Constant OCamlString => "string".

Axiom qctest_map : OCamlString -> unit.
Extract Constant qctest_map => "
fun test_name ->
  let test_map = [
    (""SinglePreserve"", qctest_test_prop_SinglePreserve);
    (""MultiPreserve"", qctest_test_prop_MultiPreserve)
  ] in
  let test = List.assoc test_name test_map in
  test ()


let () =
  Printf.printf ""Entering main of qc_exec\\n""; flush stdout;
  setup_shm_aux ();
  Sys.argv.(1) |> qctest_map ; flush stdout;
".


(* `--seed N` seeds QuickChick's random state, so that the same seed reproduces
   the same trial (the same number of tests and the same counterexample).
   Without it the state is seeded from the system, as before. *)
Extract Constant newRandomSeed => "
  (let rec seed_arg i =
     if i + 1 >= Array.length Sys.argv then None
     else if Sys.argv.(i) = ""--seed"" then Some (int_of_string Sys.argv.(i + 1))
     else seed_arg (i + 1) in
   match seed_arg 1 with
   | Some seed -> Random.State.make [| seed |]
   | None -> Random.State.make_self_init ())".

Extraction "TypeBasedFuzzer_test_runner.ml" qctest_test_prop_SinglePreserve qctest_test_prop_MultiPreserve  qctest_map.
