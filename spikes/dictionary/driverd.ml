(* Run the whole call with a dictionary, written out from Rocq, on
   scripts of calls, and print each call's answer as dictcalls.c prints
   it for zlib.

   One script to a line, five words, as dictcalls.c reads them: a name;
   `raw` or `zlib`; the stream in hexadecimal; which request for memory
   the allocator refuses, counted from 1 with inflateInit2's first; and
   the calls.  Where the function answers nothing, ` ?` is printed and
   the script ends there. *)
module D = Dwhole

let die name what =
  prerr_endline ("driver: " ^ name ^ ": " ^ what);
  exit 1

let rec positive_of_int n =
  if n = 1 then D.XH
  else if n land 1 = 0 then D.XO (positive_of_int (n lsr 1))
  else D.XI (positive_of_int (n lsr 1))

let z_of_int n = if n = 0 then D.Z0 else D.Zpos (positive_of_int n)

let rec int_of_positive = function
  | D.XH -> 1
  | D.XO p -> 2 * int_of_positive p
  | D.XI p -> 2 * int_of_positive p + 1

let int_of_z = function
  | D.Z0 -> 0
  | D.Zpos p -> int_of_positive p
  | D.Zneg p -> - (int_of_positive p)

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
    if i < from then acc else build (D.Cons (z_of_int bytes.(i), acc)) (i - 1)
  in
  build D.Nil (from + count - 1)

let nat_of_int n =
  let rec more acc n = if n = 0 then acc else more (D.S acc) (n - 1) in
  more D.O n

let int_of_nat n =
  let rec count acc = function D.O -> acc | D.S n -> count (acc + 1) n in
  count 0 n

let add_hex out bytes =
  let rec each n = function
    | D.Nil -> n
    | D.Cons (z, rest) ->
        Buffer.add_string out (Printf.sprintf "%02x" (int_of_z z));
        each (n + 1) rest
  in
  each 0 bytes

let list_of_array bytes = coq_list_of bytes 0 (Array.length bytes)

let () =
  try
    while true do
      let line = String.trim (input_line stdin) in
      if line <> "" then
        match String.split_on_char ' ' line with
        | [ name; kind; hex; refuse; calls ] ->
            let bytes = bytes_of_hex name hex in
            let n = Array.length bytes in
            let refuse = int_of_string refuse in
            let out = Buffer.create 256 and data = Buffer.create 256 in
            Buffer.add_string out name;
            if refuse = 1 then Buffer.add_string out " init:-4"
            else begin
              Buffer.add_string out " init:0";
              let state =
                ref (D.dstart (match kind with
                               | "raw" -> D.Raw
                               | "zlib" -> D.Zlib_wrapped
                               | _ -> die name "neither raw nor zlib"))
              in
              let requests = ref 1 and pos = ref 0 and going = ref true in
              List.iter
                (fun c ->
                  if !going then begin
                    let granted =
                      if !requests + 1 = refuse then D.False else D.True in
                    match String.split_on_char ':' c with
                    | [ "d"; dhex ] ->
                        let dict = list_of_array (bytes_of_hex name dhex) in
                        (match D.set_dictionary !state dict granted with
                         | D.None ->
                             Buffer.add_string out " ?";
                             going := false
                         | D.Some (D.Pair (D.Pair (ret, asked), state')) ->
                             state := state';
                             let asked = match asked with D.True -> 1 | D.False -> 0 in
                             requests := !requests + asked;
                             Buffer.add_string out
                               (Printf.sprintf " d:%d:%d:%08x" (int_of_z ret)
                                  asked (int_of_z (D.dadler state'))))
                    | [ "i"; offered; room; flush ] ->
                        let offer = min (int_of_string offered) (n - !pos) in
                        let how =
                          match flush with
                          | "n" -> D.No_flush
                          | "s" -> D.Sync_flush
                          | "f" -> D.Finish
                          | _ -> die name "a flush value that is not n, s or f"
                        in
                        let call =
                          { D.given = coq_list_of bytes !pos offer;
                            D.room = nat_of_int (int_of_string room);
                            D.how = how; D.granted = granted }
                        in
                        (match D.dwhole_call !state call with
                         | D.None ->
                             Buffer.add_string out " ?";
                             going := false
                         | D.Some (D.Pair (a, state')) ->
                             let used = int_of_nat a.D.used in
                             let wrote = add_hex data a.D.written in
                             if used > offer then die name "took more than it was given";
                             state := state';
                             pos := !pos + used;
                             let asked = match a.D.asked with D.True -> 1 | D.False -> 0 in
                             requests := !requests + asked;
                             Buffer.add_string out
                               (Printf.sprintf " i:%d:%d:%d:%d:%d:%d:%08x"
                                  (int_of_z a.D.ret) used wrote asked
                                  (int_of_nat a.D.total_in)
                                  (int_of_nat a.D.total_out)
                                  (int_of_z a.D.adler)))
                    | _ -> die name "a call that is neither i:N:ROOM:F nor d:HEX"
                  end)
                (String.split_on_char ',' calls)
            end;
            Buffer.add_char out ' ';
            if Buffer.length data = 0 then Buffer.add_char out '-'
            else Buffer.add_buffer out data;
            print_endline (Buffer.contents out)
        | _ -> die "?" "a script is five words"
    done
  with End_of_file -> ()
