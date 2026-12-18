From QuickChick Require Import QuickChick.

Set Warnings "-extraction-opaque-accessed,-extraction".

From STLC Require Import SpecificationBasedGenerator.

Axiom num_tests : nat. 
Extract Constant num_tests => "max_int".

Definition qctest_test_prop_SinglePreserve := (fun _ : unit => print_extracted_coq_string ("{" ++ show (withTime(fun tt => (quickCheckWith (updMaxDiscard (updMaxSuccess (updAnalysis stdArgs true) num_tests) num_tests) test_prop_SinglePreserve))) ++ "}")).
Definition qctest_test_prop_MultiPreserve := (fun _ : unit => print_extracted_coq_string ("{" ++ show (withTime(fun tt => (quickCheckWith (updMaxDiscard (updMaxSuccess (updAnalysis stdArgs true) num_tests) num_tests) test_prop_MultiPreserve))) ++ "}")).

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


(* Run the test with stdout going to an unlinked temporary file, and return
   what it printed, line by line. *)
let capture_stdout run =
  flush stdout;
  let tmp = Filename.temp_file ""etna"" "".out"" in
  let fd = Unix.openfile tmp [Unix.O_RDWR; Unix.O_TRUNC] 0o600 in
  Sys.remove tmp;
  let saved = Unix.dup Unix.stdout in
  Unix.dup2 fd Unix.stdout;
  run (); flush stdout;
  Unix.dup2 saved Unix.stdout; Unix.close saved;
  ignore (Unix.lseek fd 0 Unix.SEEK_SET);
  let ic = Unix.in_channel_of_descr fd in
  let rec lines acc = match input_line ic with
    | l -> lines (l :: acc)
    | exception End_of_file -> List.rev acc in
  let ls = lines [] in
  close_in ic; ls

let starts_with prefix s =
  String.length s >= String.length prefix && String.sub s 0 (String.length prefix) = prefix

let contains sub s =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

(* Report the result line with the failing case, the way `Replay` reads it,
   as its `counterexample`. A failing case is printed by `show_expr` on a line
   of its own (see Serialize.v); the result lines start with `{`. *)
let () =
  let property = Sys.argv.(1) in
  let lines = capture_stdout (fun () -> property |> qctest_map) in
  let results, args = List.partition (starts_with ""{"") lines in
  List.iter (fun r ->
    match args with
    | c :: _ when contains {|""status"": ""found_bug""|} r ->
      print_endline (String.sub r 0 (String.length r - 1) ^ {|, ""counterexample"": ""|} ^ c ^ {|""}|})
    | _ -> print_endline r) results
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


Extraction "SpecificationBasedGenerator_test_runner.ml" qctest_test_prop_SinglePreserve qctest_test_prop_MultiPreserve  qctest_map.
