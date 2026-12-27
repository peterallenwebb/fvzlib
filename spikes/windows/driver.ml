(* Run the extracted function with a window call by call, and print what
   each call ends with, as wpieces.c prints it for zlib.

   Arguments: `raw N`, raw Deflate with a window of 2^N bytes, N from 8
   to 15; or `zlib N`, a zlib stream with the window asked for, N nought
   or from 8 to 15.  A third argument is a version that is wrong on
   purpose, to see that the trial tells:
     planted       one is added to the count of data of a call that
                   goes on
     next-off      the first switch of Window.v is off: a copy read
                   with no room left is looked at where it is read
     waiting-off   the second is off: a copy once begun is finished
     both-off      both are off
     larger        the window is twice the one asked for (raw only, and
                   not for 15)

   Standard input, one case to a line: a name, the bytes in hexadecimal
   (`-` for none), the lengths of the pieces with commas between, and
   the room given to each call, with commas between, gone round again
   when it runs out.

   The calls are those of a caller that calls again.  A piece is given.
   While a call fills its room, another call is made with what is left
   of the piece, be it nothing, and new room.  Then the next piece is
   given. *)
module P = Wpieces

let fail name what =
  prerr_endline ("driver: " ^ name ^ ": " ^ what);
  exit 1

let rec positive_of_int n =
  if n = 1 then P.XH
  else if n land 1 = 0 then P.XO (positive_of_int (n lsr 1))
  else P.XI (positive_of_int (n lsr 1))

let z_of_int n = if n = 0 then P.Z0 else P.Zpos (positive_of_int n)

let rec int_of_positive = function
  | P.XH -> 1
  | P.XO p -> 2 * int_of_positive p
  | P.XI p -> 2 * int_of_positive p + 1

let int_of_z = function
  | P.Z0 -> 0
  | P.Zpos p -> int_of_positive p
  | P.Zneg p -> - (int_of_positive p)

let digit name c =
  match c with
  | '0' .. '9' -> Char.code c - Char.code '0'
  | 'a' .. 'f' -> Char.code c - Char.code 'a' + 10
  | _ -> fail name "not a hexadecimal digit"

let ints_of_hex name hex =
  let hex = if hex = "-" then "" else hex in
  if String.length hex mod 2 <> 0 then fail name "half a byte";
  List.init (String.length hex / 2) (fun i ->
      digit name hex.[2 * i] * 16 + digit name hex.[2 * i + 1])

let rec coq_list = function
  | [] -> P.Nil
  | x :: rest -> P.Cons (z_of_int x, coq_list rest)

let length l =
  let rec count n = function P.Nil -> n | P.Cons (_, rest) -> count (n + 1) rest in
  count 0 l

let hex_of_bytes bytes =
  let out = Buffer.create 64 in
  let rec each = function
    | P.Nil -> ()
    | P.Cons (z, rest) ->
        Buffer.add_string out (Printf.sprintf "%02x" (int_of_z z));
        each rest
  in
  each bytes;
  if Buffer.length out = 0 then "-" else Buffer.contents out

let rec take n l =
  if n = 0 then ([], l)
  else match l with
    | [] -> failwith "take"
    | x :: rest -> let (a, b) = take (n - 1) rest in (x :: a, b)

let nat_of_int n =
  let rec more acc n = if n = 0 then acc else more (P.S acc) (n - 1) in
  more P.O n

let int_of_nat n =
  let rec count acc = function P.O -> acc | P.S n -> count (acc + 1) n in
  count 0 n

let rec turned acc = function
  | P.Nil -> acc
  | P.Cons (x, rest) -> turned (P.Cons (x, acc)) rest

(* What the function with a window keeps: the place, the data newest
   first with its count, the data that waits, and three more. *)
let core_data = function
  | P.Pair (P.Pair (P.Pair (P.Pair (P.Pair (_, P.Pair (newest_first, _)),
                                    _), _), _), _) ->
      turned P.Nil newest_first

let core_total = function
  | P.Pair (P.Pair (P.Pair (P.Pair (P.Pair (_, P.Pair (_, count)), _), _),
                    _), _) -> int_of_z count

let usage () =
  prerr_endline
    "usage: model raw N | zlib N [planted|next-off|waiting-off|both-off|larger]";
  exit 2

let (kind, bits, version) =
  match Array.to_list Sys.argv with
  | [ _; k; n ] -> (k, int_of_string n, "")
  | [ _; k; n; v ] -> (k, int_of_string n, v)
  | _ -> usage ()

let () =
  if not (List.mem version
            [ ""; "planted"; "next-off"; "waiting-off"; "both-off"; "larger" ])
  then usage ()

let planted = if version = "planted" then 1 else 0

let yes b = if b then P.True else P.False

let next = yes (version <> "next-off" && version <> "both-off")

let waiting = yes (version <> "waiting-off" && version <> "both-off")

let () =
  if kind <> "raw" && kind <> "zlib" then usage ();
  if kind = "raw" && (bits < 8 || bits > 15) then usage ();
  if kind = "zlib" && bits <> 0 && (bits < 8 || bits > 15) then usage ()

type answer = Done | Refused | Dict of int | Wants | Full

(* One call of either kind, as: the answer, the new state, the bytes
   taken, the data so far, and the bits kept. *)
let raw_window =
  let n = if kind = "raw" then bits else 15 in
  z_of_int (1 lsl (if version = "larger" && n < 15 then n + 1 else n))

let call_raw state left room =
  match P.raw_call_w next waiting raw_window state (coq_list left) room with
  | P.None -> None
  | P.Some (P.Pair (P.Pair (P.Pair (how, state'), taken), _)) ->
      let core = match state' with P.Pair (P.Pair (k, _), _) -> k in
      let held = match state' with P.Pair (P.Pair (_, h), _) -> h in
      let answer = match how with
        | P.RDone -> Done | P.RRefused -> Refused
        | P.RWants -> Wants | P.RFull -> Full in
      Some (answer, state', int_of_nat taken, core, length held)

let call_zlib state left room =
  match P.zlib_call_w next waiting (z_of_int bits) state (coq_list left) room with
  | P.None -> None
  | P.Some (P.Pair (P.Pair (P.Pair (how, state'), taken), _)) ->
      let shaped = match state' with P.Pair (_, P.Pair (_, c)) -> c in
      let core = match shaped with P.Pair (P.Pair (k, _), _) -> k in
      let held = match shaped with P.Pair (P.Pair (_, h), _) -> h in
      let answer = match how with
        | P.ZDone -> Done | P.ZRefused -> Refused
        | P.ZWants -> Wants | P.ZFull -> Full
        | P.ZDict ->
            (match state' with
             | P.Pair (P.ZAsked id, _) -> Dict (int_of_z id)
             | _ -> Dict (-1)) in
      Some (answer, state', int_of_nat taken, core, length held)

let run one_call first name out bytes sizes rooms =
  let rooms = Array.of_list rooms in
  let turn = ref 0 in
  let last = ref None in
  let data () = match !last with None -> P.Nil | Some core -> core_data core in
  let rec piece state left bytes sizes total =
    match sizes with
    | [] -> data ()
    | n :: sizes ->
        if left <> [] then
          fail name "input left though the room was not filled";
        let (now, bytes) = take n bytes in
        calls state now bytes sizes total
  and calls state left bytes sizes total =
    let room = rooms.(!turn mod Array.length rooms) in
    incr turn;
    match one_call state left (nat_of_int room) with
    | None -> fail name "the function ran out of rounds"
    | Some (answer, state', taken, core, kept) ->
        if taken > List.length left then
          fail name "a call took more than it was given";
        let (_, left') = take taken left in
        let total' = core_total core in
        let wrote = total' - total in
        last := Some core;
        (match answer with
         | Done ->
             Buffer.add_string out (Printf.sprintf " end:%d:%d" taken total');
             data ()
         | Refused ->
             Buffer.add_string out (Printf.sprintf " bad:%d:%d" taken total');
             data ()
         | Dict id ->
             Buffer.add_string out
               (Printf.sprintf " dict:%d:%d:%08x" taken total' id);
             data ()
         | Wants | Full ->
             if answer = Wants && left' <> [] then
               fail name "a call wants input with input left";
             if answer = Full && kept >= 8 then
               fail name "a call stopped for room and keeps a whole byte";
             if taken = 0 && wrote = 0 then
               Buffer.add_string out
                 (Printf.sprintf " buf:0:%d" (total' + planted))
             else
               Buffer.add_string out
                 (Printf.sprintf " ok:%d:%d" taken (total' + planted));
             if wrote = room then calls state' left' bytes sizes total'
             else piece state' left' bytes sizes total')
  in
  piece first [] bytes sizes 0

let () =
  try
    while true do
      let line = input_line stdin in
      match String.split_on_char ' ' line with
      | [ name; hex; cuts; rooms ] ->
          let bytes = ints_of_hex name hex in
          let sizes = List.map int_of_string (String.split_on_char ',' cuts) in
          let rooms = List.map int_of_string (String.split_on_char ',' rooms) in
          if List.for_all (fun r -> r = 0) rooms then
            fail name "no room at any call";
          let out = Buffer.create 256 in
          Buffer.add_string out name;
          let data =
            if kind = "raw" then
              run call_raw P.shaped_start_wf name out bytes sizes rooms
            else run call_zlib P.zlib_start_w name out bytes sizes rooms in
          Buffer.add_string out (" " ^ hex_of_bytes data);
          print_endline (Buffer.contents out)
      | _ -> fail line "not a name, bytes, cuts and rooms"
    done
  with End_of_file -> ()
