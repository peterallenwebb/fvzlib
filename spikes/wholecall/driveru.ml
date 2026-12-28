(* Run uncompress2 as a program over the function, written out from
   Rocq, and print what it gives as ucalls.c prints it for zlib's
   uncompress2.

   Standard input, one case to a line, four words: a name; the source
   in hexadecimal (`-` for none); the room; and which request for
   memory the allocator refuses, counted from one, or 0 for none.  The
   destination has that many bytes of room, each a5 before the call.
   The first request is the state's.  The second is the window's, and a
   stream whose window was refused asks for nothing more.

   For each case one line: the name; the result; the destination's
   length after; the source's length after; how many requests for
   memory the stream's life has; what its end gave back, in order, a
   letter for each, S for the state and W for the window (`-` for
   nothing); and the destination's bytes after, all of them, in
   hexadecimal (`-` for none). *)
open Datatypes
open BinNums

let die name what =
  prerr_endline ("driveru: " ^ name ^ ": " ^ what);
  exit 1

let rec positive_of_int n =
  if n = 1 then Coq_xH
  else if n land 1 = 0 then Coq_xO (positive_of_int (n lsr 1))
  else Coq_xI (positive_of_int (n lsr 1))

let z_of_int n = if n = 0 then Z0 else Zpos (positive_of_int n)

let rec int_of_positive = function
  | Coq_xH -> 1
  | Coq_xO p -> 2 * int_of_positive p
  | Coq_xI p -> 2 * int_of_positive p + 1

let int_of_z = function
  | Z0 -> 0
  | Zpos p -> int_of_positive p
  | Zneg p -> - (int_of_positive p)

let digit name c =
  match c with
  | '0' .. '9' -> Char.code c - Char.code '0'
  | 'a' .. 'f' -> Char.code c - Char.code 'a' + 10
  | _ -> die name "not a hexadecimal digit"

let coq_list_of_hex name hex =
  let hex = if hex = "-" then "" else hex in
  if String.length hex mod 2 <> 0 then die name "half a byte";
  let rec build acc i =
    if i < 0 then acc
    else
      build
        (Coq_cons
           (z_of_int (digit name hex.[2 * i] * 16 + digit name hex.[2 * i + 1]),
            acc))
        (i - 1)
  in
  build Coq_nil (String.length hex / 2 - 1)

let nat_of_int n =
  let rec more acc n = if n = 0 then acc else more (S acc) (n - 1) in
  more O n

let int_of_nat n =
  let rec count acc = function O -> acc | S n -> count (acc + 1) n in
  count 0 n

let rec filled acc n = if n = 0 then acc else filled (Coq_cons (z_of_int 0xa5, acc)) (n - 1)

let () =
  try
    while true do
      let line = String.trim (input_line stdin) in
      if line <> "" then
        match String.split_on_char ' ' line with
        | [ name; hex; room; refuse ] ->
            let room = int_of_string room in
            let refuse = int_of_string refuse in
            if refuse < 0 || refuse > 2 then die name "the request refused is 0, 1 or 2";
            let source = coq_list_of_hex name hex in
            (match
               WholeUncompress.uncompress2_fn source (nat_of_int room)
                 (if refuse = 1 then Coq_false else Coq_true)
                 (fun _ -> if refuse = 2 then Coq_false else Coq_true)
                 (filled Coq_nil room)
             with
             | None -> die name "the program gave no answer"
             | Some (Coq_pair (Coq_pair (Coq_pair (Coq_pair (life, result), dest), dl), sl)) ->
                 let out = Buffer.create 256 in
                 (* one request for the state, and one for each call
                    that asked for the window *)
                 let rec asked n = function
                   | Coq_nil -> n
                   | Coq_cons (Coq_pair (_, a), rest) ->
                       asked
                         (match a.InflateStream.asked with
                          | Coq_true -> n + 1
                          | Coq_false -> n)
                         rest
                 in
                 let requests = asked 1 life.InflateStream.calls in
                 let back = Buffer.create 4 in
                 (match life.InflateStream.ended with
                  | Some (Coq_pair (_, pieces)) ->
                      let rec each = function
                        | Coq_nil -> ()
                        | Coq_cons (p, rest) ->
                            Buffer.add_char back
                              (match p with
                               | InflateStream.The_state -> 'S'
                               | InflateStream.The_window -> 'W');
                            each rest
                      in
                      each pieces
                  | None -> ());
                 if Buffer.length back = 0 then Buffer.add_char back '-';
                 Buffer.add_string out
                   (Printf.sprintf "%s %d %d %d %d %s " name (int_of_z result)
                      (int_of_nat dl) (int_of_nat sl) requests
                      (Buffer.contents back));
                 let rec each n = function
                   | Coq_nil -> n
                   | Coq_cons (z, rest) ->
                       Buffer.add_string out (Printf.sprintf "%02x" (int_of_z z));
                       each (n + 1) rest
                 in
                 if each 0 dest = 0 then Buffer.add_char out '-';
                 print_endline (Buffer.contents out))
        | _ -> die "?" "a case is four words"
    done
  with End_of_file -> ()
