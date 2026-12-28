(* Run the whole call with any window, written out from Rocq, on cases
   of calls, and print each call's answer as calls.c prints it for zlib.

   Standard input, one case to a line, five words: a name; `raw` or
   `zlib`; the window asked for, 8 to 15, or 0 for a zlib stream's own;
   the bytes in hexadecimal (`-` for none); and the calls, with commas
   between.  A call is N:ROOM:FLUSH:ANSWER: the bytes offered, counted
   from the first byte no call has used, and fewer if fewer are left;
   the room; n, s or f for Z_NO_FLUSH, Z_SYNC_FLUSH and Z_FINISH; and g
   or r, for an allocator that grants or refuses what this call asks.
   A call may have a fifth part, K.HH: before the call the caller
   changes a byte that no call has used, the one K places after the
   first such byte, to HH in hexadecimal.  Past the end of the bytes it
   changes nothing.

   For each case one line: the name; for each call
   RET:USED:WROTE:ASKED:TOTAL_IN:TOTAL_OUT:ADLER; all the data written,
   in hexadecimal; and what inflateEnd gives back, in order: W for the
   window, if it was made, and S for the state.  ASKED is the bytes the
   call asked the allocator for, or 0 if it asked for nothing. *)
module W = Anywindow

let die name what =
  prerr_endline ("driver: " ^ name ^ ": " ^ what);
  exit 1

let rec positive_of_int n =
  if n = 1 then W.XH
  else if n land 1 = 0 then W.XO (positive_of_int (n lsr 1))
  else W.XI (positive_of_int (n lsr 1))

let z_of_int n = if n = 0 then W.Z0 else W.Zpos (positive_of_int n)

let rec int_of_positive = function
  | W.XH -> 1
  | W.XO p -> 2 * int_of_positive p
  | W.XI p -> 2 * int_of_positive p + 1

let int_of_z = function
  | W.Z0 -> 0
  | W.Zpos p -> int_of_positive p
  | W.Zneg p -> - (int_of_positive p)

let digit name c =
  match c with
  | '0' .. '9' -> Char.code c - Char.code '0'
  | 'a' .. 'f' -> Char.code c - Char.code 'a' + 10
  | _ -> die name "not a hexadecimal digit"

let bytes_of_hex name hex =
  let hex = if hex = "-" then "" else hex in
  if String.length hex mod 2 <> 0 then die name "half a byte";
  Array.init (String.length hex / 2) (fun i ->
      digit name hex.[2 * i] * 16 + digit name hex.[2 * i + 1])

let coq_list_of bytes from count =
  let rec build acc i =
    if i < from then acc else build (W.Cons (z_of_int bytes.(i), acc)) (i - 1)
  in
  build W.Nil (from + count - 1)

let nat_of_int n =
  let rec more acc n = if n = 0 then acc else more (W.S acc) (n - 1) in
  more W.O n

let int_of_nat n =
  let rec count acc = function W.O -> acc | W.S n -> count (acc + 1) n in
  count 0 n

let add_hex out bytes =
  let rec each n = function
    | W.Nil -> n
    | W.Cons (z, rest) ->
        Buffer.add_string out (Printf.sprintf "%02x" (int_of_z z));
        each (n + 1) rest
  in
  each 0 bytes

let () =
  try
    while true do
      let line = String.trim (input_line stdin) in
      if line <> "" then
        match String.split_on_char ' ' line with
        | [ name; kind; bits; hex; calls ] ->
            let bytes = bytes_of_hex name hex in
            let n = Array.length bytes in
            let state =
              ref (W.start_any (match kind with
                                | "raw" -> W.Raw
                                | "zlib" -> W.Zlib_wrapped
                                | _ -> die name "neither raw nor zlib")
                     (z_of_int (int_of_string bits)))
            in
            let pos = ref 0 in
            let out = Buffer.create 256 and data = Buffer.create 256 in
            Buffer.add_string out name;
            List.iter
              (fun c ->
                let c, edit =
                  match String.split_on_char ':' c with
                  | [ a; b; f; g; e ] -> (String.concat ":" [ a; b; f; g ], Some e)
                  | _ -> (c, None)
                in
                (match edit with
                 | None -> ()
                 | Some e -> (
                     match String.split_on_char '.' e with
                     | [ k; hh ] when String.length hh = 2 ->
                         let k = int_of_string k in
                         if k < n - !pos then
                           bytes.(!pos + k) <- digit name hh.[0] * 16 + digit name hh.[1]
                     | _ -> die name "a change that is not K.HH"));
                match String.split_on_char ':' c with
                | [ offered; room; flush; answer ] ->
                    let offer = min (int_of_string offered) (n - !pos) in
                    let how =
                      match flush with
                      | "n" -> W.No_flush
                      | "s" -> W.Sync_flush
                      | "f" -> W.Finish
                      | _ -> die name "a flush value that is not n, s or f"
                    in
                    let granted =
                      match answer with
                      | "g" -> W.True
                      | "r" -> W.False
                      | _ -> die name "an answer that is not g or r"
                    in
                    let call =
                      { W.given = coq_list_of bytes !pos offer;
                        W.room = nat_of_int (int_of_string room);
                        W.how = how; W.granted = granted }
                    in
                    (match W.any_call !state call with
                     | W.None -> die name "the function gave no answer"
                     | W.Some (W.Pair (a, state')) ->
                         let used = int_of_nat a.W.used in
                         let wrote = add_hex data a.W.written in
                         if used > offer then die name "took more than it was given";
                         state := state';
                         pos := !pos + used;
                         Buffer.add_string out
                           (Printf.sprintf " %d:%d:%d:%d:%d:%d:%08x"
                              (int_of_z a.W.ret) used wrote
                              (match a.W.asked with
                               | W.True -> int_of_z (W.window_bytes state')
                               | W.False -> 0)
                              (int_of_nat a.W.total_in)
                              (int_of_nat a.W.total_out)
                              (int_of_z a.W.adler)))
                | _ -> die name "a call that is not N:ROOM:FLUSH:ANSWER")
              (String.split_on_char ',' calls);
            Buffer.add_char out ' ';
            if Buffer.length data = 0 then Buffer.add_char out '-'
            else Buffer.add_buffer out data;
            Buffer.add_string out
              (match W.window_made !state with W.True -> " WS" | W.False -> " S");
            print_endline (Buffer.contents out)
        | _ -> die "?" "a case is five words"
    done
  with End_of_file -> ()
