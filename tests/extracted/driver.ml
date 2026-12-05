(* Run the extracted decoders on inputs, and print what each answers.

   The decoders are in decoders.ml, which Rocq writes from
   tests/extracted/Extract.v.  This file is the only OCaml here that a
   person wrote.  It reads the inputs, turns them into the lists of
   numbers that the decoders take, and prints the answers.

   The inputs come on standard input, one to a line: a name, and the bytes
   in hexadecimal, or `-` for no bytes.  That is the form the C programs
   of tests/differential read.

   The one argument says which pair of decoders:

     deflate   inflate and zlib_inflate, for raw Deflate
     zlib      decode_zlib and decode_zlib_1_4, for the zlib stream

   For each input the program prints the name and two answers, that of
   the RFCs' reading and then that of zlib's reading.

   Two more arguments are for tools/campaign.py:

     deflate-fields   for raw Deflate
     zlib-fields      for the zlib stream

   With these the program prints four answers: those of the RFCs' reading
   with one field taken from zlib's, for the known differences R1a, R1b,
   R2 and R4 in that order.  Extract.v says what they are.

   An answer is one of

     decoded:USED:DATA   the data in hexadecimal, `-` for none, and the
                         number of bytes of input used
     invalid
     incomplete
     dictionary:ID       a preset dictionary is needed, with this
                         identifier

   Anything else that happens is a failure, and the program says what on
   standard error and stops. *)

let fail name what =
  prerr_endline ("driver: " ^ name ^ ": " ^ what);
  exit 1

(* Numbers.  Rocq's are data: a positive number is its binary digits, and
   a natural number is a count of successors. *)

let rec positive_of_int n =
  if n = 1 then Decoders.XH
  else if n land 1 = 0 then Decoders.XO (positive_of_int (n lsr 1))
  else Decoders.XI (positive_of_int (n lsr 1))

let z_of_int n =
  if n = 0 then Decoders.Z0
  else if n > 0 then Decoders.Zpos (positive_of_int n)
  else Decoders.Zneg (positive_of_int (- n))

let rec int_of_positive = function
  | Decoders.XH -> 1
  | Decoders.XO p -> 2 * int_of_positive p
  | Decoders.XI p -> 2 * int_of_positive p + 1

let int_of_z = function
  | Decoders.Z0 -> 0
  | Decoders.Zpos p -> int_of_positive p
  | Decoders.Zneg p -> - (int_of_positive p)

let int_of_nat n =
  let rec count so_far = function
    | Decoders.O -> so_far
    | Decoders.S m -> count (so_far + 1) m
  in
  count 0 n

(* Bytes. *)

let digit name c =
  match c with
  | '0' .. '9' -> Char.code c - Char.code '0'
  | 'a' .. 'f' -> Char.code c - Char.code 'a' + 10
  | _ -> fail name "not a hexadecimal digit"

(* The list of numbers that the hexadecimal digits write out. *)
let bytes_of_hex name hex =
  let hex = if hex = "-" then "" else hex in
  if String.length hex mod 2 <> 0 then fail name "half a byte";
  let rec from i so_far =
    if i < 0 then so_far
    else
      let byte = digit name hex.[2 * i] * 16 + digit name hex.[2 * i + 1] in
      from (i - 1) (Decoders.Cons (z_of_int byte, so_far))
  in
  from (String.length hex / 2 - 1) Decoders.Nil

let hex_of_bytes name bytes =
  let out = Buffer.create 64 in
  let rec each = function
    | Decoders.Nil -> ()
    | Decoders.Cons (z, rest) ->
        let byte = int_of_z z in
        if byte < 0 || byte > 255 then fail name "data that is not bytes";
        Buffer.add_string out (Printf.sprintf "%02x" byte);
        each rest
  in
  each bytes;
  if Buffer.length out = 0 then "-" else Buffer.contents out

(* Answers. *)

let decoded name data used =
  Printf.sprintf "decoded:%d:%s" (int_of_nat used) (hex_of_bytes name data)

let deflate_answer name = function
  | Decoders.Decoded (data, used) -> decoded name data used
  | Decoders.Invalid -> "invalid"
  | Decoders.Incomplete -> "incomplete"

let zlib_answer name = function
  | Decoders.Zlib_decoded (data, used) -> decoded name data used
  | Decoders.Zlib_invalid -> "invalid"
  | Decoders.Zlib_incomplete -> "incomplete"
  | Decoders.Needs_dictionary id -> Printf.sprintf "dictionary:%d" (int_of_z id)

let fields =
  [ Decoders.only_r1a; Decoders.only_r1b; Decoders.only_r2; Decoders.only_r4 ]

let () =
  let answers =
    match Sys.argv with
    | [| _; "deflate" |] ->
        fun name bytes ->
          [ deflate_answer name (Decoders.inflate bytes);
            deflate_answer name (Decoders.zlib_inflate bytes) ]
    | [| _; "zlib" |] ->
        fun name bytes ->
          [ zlib_answer name (Decoders.decode_zlib bytes);
            zlib_answer name (Decoders.decode_zlib_1_4 bytes) ]
    | [| _; "deflate-fields" |] ->
        fun name bytes ->
          List.map
            (fun how -> deflate_answer name (Decoders.inflate_as how bytes))
            fields
    | [| _; "zlib-fields" |] ->
        fun name bytes ->
          List.map
            (fun how -> zlib_answer name (Decoders.decode_zlib_as how bytes))
            fields
    | _ ->
        fail "(start)"
          "the argument is `deflate`, `zlib`, `deflate-fields` or \
           `zlib-fields`"
  in
  try
    while true do
      let line = input_line stdin in
      match String.split_on_char ' ' (String.trim line) with
      | [ "" ] -> ()
      | [ name; hex ] ->
          print_endline
            (String.concat " " (name :: answers name (bytes_of_hex name hex)))
      | name :: _ -> fail name "a line is a name and the bytes"
      | [] -> ()
    done
  with End_of_file -> ()
