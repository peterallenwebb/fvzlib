(* Run the model of inflate_table on lines `NAME TYPE BITS L0,L1,...`.

   driver MODE [WRONG]

   table   NAME RET BITS USED E0 E1 ...   each E is OP:BITS:VAL, or - for
           a place that was not written; or NAME RET where no table is
           built.  This is what tables.c prints of zlib.
   decode  NAME and what the table gives beside the specification's
           code: on bit strings drawn by a fixed seed, and on every code
           of the specification's table
   sort    NAME RET W0,W1,...   the work area after zlib's sorting,
           which held 65535 in each place before; or NAME -1.  This is
           what tables.c prints of zlib with `work`.
   reckon  NAME ROOT COUNT   for a complete code that a table is built
           for: the count of entries as Room.v reckons it

   WRONG makes the answer wrong on purpose, for the test of the test:
   entry, used, root for table and decode; swap, short, spill for sort;
   more for reckon. *)
module M = Tablemodel

let ty_of = function
  | "codes" -> M.CODES | "lens" -> M.LENS | "dists" -> M.DISTS
  | s -> failwith ("type " ^ s)

let seed = ref 0
let next_random () =
  seed := (!seed * 1103515245 + 12345) land 0x3fffffff;
  !seed lsr 8

let show_entry = function
  | None -> " -"
  | Some ((op, b), v) -> Printf.sprintf " %d:%d:%d" op b v

(* The last written entry with its value one more. *)
let wrong_entry t =
  let a = Array.of_list t in
  let rec last i =
    if i < 0 then () else
      match a.(i) with
      | Some ((op, b), v) -> a.(i) <- Some ((op, b), v + 1)
      | None -> last (i - 1) in
  last (Array.length a - 1);
  Array.to_list a

(* The first entry with its value one more. *)
let wrong_first t =
  match t with
  | Some ((op, b), v) :: rest -> Some ((op, b), v + 1) :: rest
  | t -> t

let rec without_last = function
  | [] | [_] -> []
  | x :: rest -> x :: without_last rest

let table name root t wrong =
  let t = match wrong with
    | "entry" -> wrong_entry t | "used" -> without_last t | _ -> t in
  let root = if wrong = "root" then root + 1 else root in
  let b = Buffer.create 4096 in
  Buffer.add_string b (Printf.sprintf "%s 0 %d %d" name root (List.length t));
  List.iter (fun e -> Buffer.add_string b (show_entry e)) t;
  print_endline (Buffer.contents b)

let decode name ty lens root t draws wrong =
  let t = if wrong = "entry" then wrong_first t else t in
  seed := Hashtbl.hash name;
  let c = Array.make 6 0 in
  for _ = 1 to draws do
    let n = next_random () mod 41 in
    let bs = List.init n (fun _ -> next_random () land 1 = 1) in
    let v = match M.verdict_of ty lens t root bs with
      | M.Same_symbol -> 0 | M.Same_short -> 1 | M.Bad_marked -> 2
      | M.Bad_wants_more -> 3 | M.Differ -> 4 | M.Not_written -> 5 in
    c.(v) <- c.(v) + 1
  done;
  let tail = [true; false; true; true; false; true; false; false;
              true; true; true; false; false; false; true; false] in
  let wrong_codes = M.codes_wrong ty lens t root []
                    + M.codes_wrong ty lens t root tail in
  Printf.printf
    "%s symbol %d short %d marked %d more %d differ %d unwritten %d codeswrong %d holes %d full %b single %b\n"
    name c.(0) c.(1) c.(2) c.(3) c.(4) c.(5) wrong_codes (M.unwritten t)
    (M.spec_full lens) (M.spec_single lens)

let sort name ret lens wrong =
  let w = Array.of_list (M.sort_symbols lens (List.map (fun _ -> 65535) lens)) in
  let k = List.length (List.filter (fun l -> l <> 0) lens) in
  (match wrong with
   | "swap" -> if k >= 2 then begin
       let a = w.(k - 1) in w.(k - 1) <- w.(k - 2); w.(k - 2) <- a end
   | "short" -> if k >= 1 then w.(k - 1) <- 65535
   | "spill" -> if k < Array.length w then w.(k) <- 0
   | _ -> ());
  Printf.printf "%s %s %s\n" name ret
    (String.concat "," (Array.to_list (Array.map string_of_int w)))

let reckon name lens root wrong =
  if M.spec_full lens then begin
    let cs = List.init 15 (fun i ->
        List.length (List.filter (fun l -> l = i + 1) lens)) in
    let n = M.reckon root cs + (if wrong = "more" then 1 else 0) in
    Printf.printf "%s %d %d\n" name root n
  end

let () =
  let mode = Sys.argv.(1) in
  let wrong = if Array.length Sys.argv > 2 then Sys.argv.(2) else "" in
  try
    while true do
      let line = input_line stdin in
      match String.split_on_char ' ' line with
      | [name; ty; bits; lens] ->
        let ty = ty_of ty and bits = int_of_string bits in
        let lens = List.map int_of_string (String.split_on_char ',' lens) in
        let built = M.inflate_table ty lens bits in
        let ret = match built with
          | M.Invalid -> "-1" | M.Not_enough -> "1" | M.Stuck -> "STUCK"
          | M.Built _ -> "0" in
        (match mode, built with
         | "sort", M.Invalid -> Printf.printf "%s -1\n" name
         | "sort", _ -> sort name ret lens wrong
         | "table", M.Built (t, root) -> table name root t wrong
         | "table", _ -> Printf.printf "%s %s\n" name ret
         | "decode", M.Built (t, root) -> decode name ty lens root t 50 wrong
         | "reckon", M.Built (_, root) -> reckon name lens root wrong
         | _, _ -> ())
      | _ -> ()
    done
  with End_of_file -> ()
