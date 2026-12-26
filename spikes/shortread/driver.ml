(* Run the extracted decoder call by call, and print what each call ends
   with.  For the trial against zlib, trial.py.

   One argument says which decoder:
     plain         that of Items.v
     timed         that of Timing.v
     planted       the second, with a difference planted on purpose,
                   which the trial has to catch
     fast          that of Fast.v
     room          that of Room.v, which is given room for the output
     room-planted  the fourth, with a difference planted on purpose
     room-fast     that of FastRoom.v: the fourth, made fast
     room-stops, room-takes, room-refuses
                   the fourth with one of its three switches off: it
                   stops as soon as the room is used up; it takes a byte
                   of a stored block with no room; it refuses a copy
                   from too far back as soon as it is read

   Standard input, one case to a line: a name, the bytes in hexadecimal
   (`-` for none), and the lengths of the pieces, with commas between.
   For the decoders with room a fourth word: the room given to each
   call, with commas between, gone round again when it runs out.

   For each case one line: the name; for each call KIND:USED:OUT, where
   KIND is ok (the call stopped for want of input or of room), end (the
   stream ended), bad (the input was refused) or buf (the call used no
   byte and wrote none), USED is the bytes of input the call used and
   OUT the bytes of data so far; and the data in hexadecimal.  USED is
   `?` for bad: these decoders do not say it.

   With room, the calls are those of a caller that calls again.  A
   piece is given.  While a call fills its room, another call is made
   with what is left of the piece, be it nothing, and new room.  Then
   the next piece is given.  zlib's program, pieces.c, makes the same
   calls.  The loop of RoomPieces.v and the caller of
   spikes/streamobligations are other callers: see the README. *)

let fail name what =
  prerr_endline ("driver: " ^ name ^ ": " ^ what);
  exit 1

let rec positive_of_int n =
  if n = 1 then Pieces.XH
  else if n land 1 = 0 then Pieces.XO (positive_of_int (n lsr 1))
  else Pieces.XI (positive_of_int (n lsr 1))

let z_of_int n =
  if n = 0 then Pieces.Z0 else Pieces.Zpos (positive_of_int n)

let rec int_of_positive = function
  | Pieces.XH -> 1
  | Pieces.XO p -> 2 * int_of_positive p
  | Pieces.XI p -> 2 * int_of_positive p + 1

let int_of_z = function
  | Pieces.Z0 -> 0
  | Pieces.Zpos p -> int_of_positive p
  | Pieces.Zneg p -> - (int_of_positive p)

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
  | [] -> Pieces.Nil
  | x :: rest -> Pieces.Cons (z_of_int x, coq_list rest)

let length l =
  let rec count n = function
    | Pieces.Nil -> n
    | Pieces.Cons (_, rest) -> count (n + 1) rest
  in
  count 0 l

let length_bits = length

let hex_of_bytes bytes =
  let out = Buffer.create 64 in
  let rec each = function
    | Pieces.Nil -> ()
    | Pieces.Cons (z, rest) ->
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

let fail_usage () =
  prerr_endline
    "usage: model plain|timed|planted|fast|room|room-planted|room-fast|\
     room-stops|room-takes|room-refuses";
  exit 2

let variant =
  if Array.length Sys.argv <> 2 then fail_usage () else Sys.argv.(1)

let call =
  match variant with
  | "plain" -> Pieces.zlib_call
  | "timed" | "planted" | "fast" -> Pieces.zlib_call_z
  | "room" | "room-planted" | "room-fast" | "room-stops" | "room-takes"
  | "room-refuses" ->
      Pieces.zlib_call_z
  | _ -> fail_usage ()

let with_room = String.length variant >= 4 && String.sub variant 0 4 = "room"

let yes b = if b then Pieces.True else Pieces.False

let room_call =
  Pieces.zlib_room_call
    (yes (variant <> "room-stops"))
    (yes (variant <> "room-takes"))
    (yes (variant <> "room-refuses"))

(* The planted difference: every call that waits says one byte of data
   more than there is. *)
let planted =
  if variant = "planted" || variant = "room-planted" then 1 else 0

let rec nat_of_int n =
  if n = 0 then Pieces.O else Pieces.S (nat_of_int (n - 1))

(* The data of the function of Room.v, and how much of it there is. *)
let room_data = function
  | Pieces.Pair (Pieces.Pair (Pieces.Pair (_, data), _), _) -> data

let room_total state = length (room_data state)

(* The same of the function of FastRoom.v.  It keeps its data newest
   first, and the count of it beside. *)
let rec turned acc = function
  | Pieces.Nil -> acc
  | Pieces.Cons (x, rest) -> turned (Pieces.Cons (x, acc)) rest

let fast_room_data = function
  | Pieces.Pair (Pieces.Pair (Pieces.Pair (_, Pieces.Pair (newest_first, _)),
                              _), _) ->
      turned Pieces.Nil newest_first

let fast_room_total = function
  | Pieces.Pair (Pieces.Pair (Pieces.Pair (_, Pieces.Pair (_, count)), _), _)
    -> int_of_z count

(* The calls of a decoder with room: `one_call` is a call of it, `first`
   the state it starts from, `total_of` the bytes of data a state has
   and `data_of` the data.  `given` is the bytes of all the pieces given
   so far, and `used` those the calls have used. *)
let room_calls one_call first total_of data_of name out bytes sizes rooms =
  let rooms = Array.of_list rooms in
  let turn = ref 0 in
  let rec piece state held bytes sizes given used total =
    match sizes with
    | [] -> data_of state
    | n :: sizes ->
        let (now, bytes) = take n bytes in
        calls state held (coq_list now) bytes sizes (given + n) used total
  and calls state held now bytes sizes given used total =
    let room = rooms.(!turn mod Array.length rooms) in
    incr turn;
    match one_call state held now (nat_of_int room) with
    | Pieces.None -> fail name "the decoder ran out of rounds"
    | Pieces.Some
        (Pieces.Pair (Pieces.Pair (Pieces.Pair (how, state'), rest), _)) ->
        let total' = total_of state' in
        let used' =
          match how with
          | Pieces.RWants -> given
          | _ -> given - length_bits rest / 8 in
        let wrote = total' - total in
        (match how with
         | Pieces.RDone ->
             Buffer.add_string out
               (Printf.sprintf " end:%d:%d" (used' - used) total');
             data_of state'
         | Pieces.RRefused ->
             Buffer.add_string out (Printf.sprintf " bad:?:%d" total');
             data_of state'
         | Pieces.RWants | Pieces.RFull ->
             if used' = used && wrote = 0 then
               Buffer.add_string out
                 (Printf.sprintf " buf:0:%d" (total' + planted))
             else
               Buffer.add_string out
                 (Printf.sprintf " ok:%d:%d" (used' - used)
                    (total' + planted));
             if wrote = room then
               calls state' rest Pieces.Nil bytes sizes given used' total'
             else piece state' rest bytes sizes given used' total')
  in
  piece first Pieces.Nil bytes sizes 0 0 0

(* The calls of the fast decoder.  It keeps its data newest first, and
   the count of it beside. *)
let fast_calls name out bytes sizes =
  let data_of = function
    | Pieces.Pair (_, Pieces.Pair (newest_first, count)) ->
        (newest_first, int_of_z count) in
  let rec calls state held bytes sizes =
    match sizes with
    | [] -> fst (data_of state)
    | n :: sizes ->
        let (piece, bytes) = take n bytes in
        (match Pieces.zlib_call_f state held (coq_list piece) with
         | None -> fail name "the decoder ran out of rounds"
         | Some (Pieces.Pair (Pieces.Pair (how, state'), rest)) ->
             let (data, total) = data_of state' in
             (match how with
              | Pieces.Wants ->
                  Buffer.add_string out (Printf.sprintf " ok:%d:%d" n total);
                  calls state' rest bytes sizes
              | Pieces.Done ->
                  Buffer.add_string out
                    (Printf.sprintf " end:%d:%d" (n - length rest / 8) total);
                  data
              | Pieces.Refused ->
                  Buffer.add_string out (Printf.sprintf " bad:?:%d" total);
                  data))
  in
  turned Pieces.Nil (calls Pieces.start_f Pieces.Nil bytes sizes)

let () =
  try
    while true do
      let line = input_line stdin in
      match String.split_on_char ' ' line with
      | [ name; hex; cuts ] when variant = "fast" ->
          let bytes = ints_of_hex name hex in
          let sizes = List.map int_of_string (String.split_on_char ',' cuts) in
          let out = Buffer.create 256 in
          Buffer.add_string out name;
          let data = fast_calls name out bytes sizes in
          Buffer.add_string out (" " ^ hex_of_bytes data);
          print_endline (Buffer.contents out)
      | [ name; hex; cuts ] when not with_room ->
          let bytes = ints_of_hex name hex in
          let sizes = List.map int_of_string (String.split_on_char ',' cuts) in
          let out = Buffer.create 256 in
          Buffer.add_string out name;
          let rec calls state held bytes sizes =
            match sizes with
            | [] -> snd state
            | n :: sizes ->
                let (piece, bytes) = take n bytes in
                (match call state held (coq_list piece) with
                 | None -> fail name "the decoder ran out of rounds"
                 | Some (Pieces.Pair (Pieces.Pair (how, state'), rest)) ->
                     let data = snd state' in
                     let total = length data in
                     (match how with
                      | Pieces.Wants ->
                          Buffer.add_string out
                            (Printf.sprintf " ok:%d:%d" n (total + planted));
                          calls state' rest bytes sizes
                      | Pieces.Done ->
                          Buffer.add_string out
                            (Printf.sprintf " end:%d:%d"
                               (n - length rest / 8) total);
                          data
                      | Pieces.Refused ->
                          Buffer.add_string out
                            (Printf.sprintf " bad:?:%d" total);
                          data))
          and snd = function Pieces.Pair (_, b) -> b in
          let data = calls Pieces.start Pieces.Nil bytes sizes in
          Buffer.add_string out (" " ^ hex_of_bytes data);
          print_endline (Buffer.contents out)
      | [ name; hex; cuts; rooms ] when with_room ->
          let bytes = ints_of_hex name hex in
          let sizes = List.map int_of_string (String.split_on_char ',' cuts) in
          let rooms = List.map int_of_string (String.split_on_char ',' rooms) in
          let out = Buffer.create 256 in
          Buffer.add_string out name;
          let data =
            if variant = "room-fast" then
              room_calls Pieces.zlib_room_call_f Pieces.room_start_f
                fast_room_total fast_room_data name out bytes sizes rooms
            else
              room_calls room_call Pieces.room_start room_total room_data
                name out bytes sizes rooms in
          Buffer.add_string out (" " ^ hex_of_bytes data);
          print_endline (Buffer.contents out)
      | _ -> fail line "not a name, bytes and cuts"
    done
  with End_of_file -> ()
