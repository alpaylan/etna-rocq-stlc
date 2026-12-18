(* Replays serialized test cases against a property: the `test` capability.

   Usage: Replay.native <inputs-file> <property>

   <inputs-file> holds one s-expression list of cases, `(c1 c2 ...)`. Both
   properties take one argument, so a case is an expression, written as in the
   `witnesses` of etna.toml: `(App (Abs TBool (Var 0)) (Bool #t))`. A case in
   a one-element tuple, `((App (Abs TBool (Var 0)) (Bool #t)))`, is read as
   well, and so is a type in parentheses, `(TBool)`.

   The reader is written in OCaml, inside the extracted driver, rather than in
   Gallina: it has to report malformed input, and the extracted code is the
   only place that has file access and exceptions. The properties it runs are
   the extracted ones from Spec.v. *)

From QuickChick Require Import QuickChick.

Set Warnings "-extraction-opaque-accessed,-extraction".

From STLC Require Import Impl.
From STLC Require Import Spec.

Axiom replay_main : unit -> unit.
Extract Constant replay_main => "
fun () ->
  let module S = struct
    type t = A of string | L of t list
    exception Bad of string

    let parse s =
      let n = String.length s in
      let pos = ref 0 in
      let is_space c = c = ' ' || c = '\n' || c = '\t' || c = '\r' in
      let skip () = while !pos < n && is_space s.[!pos] do incr pos done in
      let rec sexp () =
        skip ();
        if !pos >= n then raise (Bad ""unexpected end of input"")
        else match s.[!pos] with
          | '(' -> incr pos; L (items ())
          | ')' -> raise (Bad ""unexpected ')'"")
          | _ ->
            let start = !pos in
            while !pos < n && not (is_space s.[!pos]) && s.[!pos] <> '(' && s.[!pos] <> ')' do incr pos done;
            A (String.sub s start (!pos - start))
      and items () =
        skip ();
        if !pos >= n then raise (Bad ""missing ')'"")
        else if s.[!pos] = ')' then (incr pos; [])
        else let x = sexp () in x :: items ()
      in
      let x = sexp () in
      skip ();
      if !pos < n then raise (Bad ""trailing input after the list of cases"");
      x

    let rec to_string = function
      | A a -> a
      | L l -> ""("" ^ String.concat "" "" (List.map to_string l) ^ "")""
  end in
  let nat = function
    | S.A a when a <> """" && String.for_all (fun c -> c >= '0' && c <= '9') a ->
      (match int_of_string_opt a with
       | Some i -> i
       | None -> raise (S.Bad (""number too large: "" ^ a)))
    | x -> raise (S.Bad (""expected a natural number, got "" ^ S.to_string x))
  in
  let rec typ = function
    | S.A ""TBool"" | S.L [S.A ""TBool""] -> TBool
    | S.L [S.A ""TFun""; t1; t2] -> let t1 = typ t1 in let t2 = typ t2 in TFun (t1, t2)
    | x -> raise (S.Bad (""expected a type, got "" ^ S.to_string x))
  in
  let rec expr = function
    | S.L [S.A ""Var""; n] -> Var (nat n)
    | S.L [S.A ""Bool""; S.A ""#t""] -> Bool true
    | S.L [S.A ""Bool""; S.A ""#f""] -> Bool false
    | S.L [S.A ""Abs""; t; e] -> let t = typ t in let e = expr e in Abs (t, e)
    | S.L [S.A ""App""; e1; e2] -> let e1 = expr e1 in let e2 = expr e2 in App (e1, e2)
    | x -> raise (S.Bad (""expected an expression, got "" ^ S.to_string x))
  in
  (* a counterexample of a one-argument property may be printed as `(e)` *)
  let case = function
    | S.L [S.L _ as x] -> expr x
    | x -> expr x
  in
  let props = [
    (""SinglePreserve"", prop_SinglePreserve);
    (""MultiPreserve"", prop_MultiPreserve)
  ] in
  let fail msg = prerr_endline (""Replay: "" ^ msg); exit 2 in
  if Array.length Sys.argv < 3 then fail ""usage: Replay.native <inputs-file> <property>"";
  let path = Sys.argv.(1) and property = Sys.argv.(2) in
  let run =
    match List.assoc_opt property props with
    | Some run -> run
    | None -> fail (""unknown property "" ^ property)
  in
  let text =
    try In_channel.with_open_bin path In_channel.input_all
    with Sys_error e -> fail e
  in
  let started = Unix.gettimeofday () in
  let tests = ref 0 and discarded = ref 0 in
  let report status extra =
    Printf.printf {|{""status"": ""%s"", ""tests"": %d, ""discarded"": %d, ""time"": ""%dns""%s}|}
      status !tests !discarded (int_of_float ((Unix.gettimeofday () -. started) *. 1e9)) extra;
    print_newline ()
  in
  try
    let cases = match S.parse text with
      | S.L cases -> cases
      | x -> raise (S.Bad ""expected a list of cases"")
    in
    let rec go = function
      | [] -> report ""passed"" """"
      | c :: rest ->
        incr tests;
        (match run (case c) with
         | None -> incr discarded; go rest
         | Some true -> go rest
         | Some false ->
           report ""found_bug"" (Printf.sprintf {|, ""counterexample"": ""%s""|} (S.to_string c)))
    in
    go cases
  with S.Bad msg -> fail msg

let () = replay_main ()
".

Extraction "Replay.ml" prop_SinglePreserve prop_MultiPreserve replay_main.
