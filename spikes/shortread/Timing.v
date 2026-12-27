(** * The same decoder, with zlib's timing in four places

    There are four places where the readers of Milestone 2 and zlib
    differ in a call.  All are about input that is no stream, and all
    are about when it is refused.  The trial against zlib, [trial.py],
    found the first two.  The collaborator's reviews found the third
    and the fourth, each on an input that the trial did not then have.

    - A repeat of the previous code length, where there is none.  The
      reader of Milestone 2 refuses it when the symbol is read.  zlib
      reads the symbol's two more bits first, so with those bits not yet
      given it waits.
    - A literal and length code with no code for the end of the block.
      zlib refuses it when the block's codes have been read.  The reader
      of Milestone 2 does not look, and reads on.
    - A code for the code lengths in which no symbol has a code.  The
      reader of Milestone 2 refuses it at once.  zlib builds a table
      for it all the same, reads one bit for every code length the
      block declares and takes each to be the length nought, and only
      then refuses the block, for want of a code for its end.  So until
      that many bits are given, it waits.
    - A distance, in a block whose code for distances has no symbol in
      it.  The reader of Milestone 2 refuses it with no bit given.
      zlib builds a table for that code all the same, of two entries
      that are no code, and needs one bit to look in it.  So with no
      bit after the length, it waits; with a bit, it refuses.

    [item_z] is [item] with those four changes.  The trial runs both.

    What is proven of [item_z] here is one thing only: an item it reads,
    the reader of [Items.v] reads the same way.  So a stream that this
    decoder decodes, that one decodes to the same data.  The other way
    about, for items read to the end of a stream, is proven in
    [RoomProgress.v]; and that [item_z] keeps its answer when more
    whole bytes come, in [RoomPieces.v].  Nothing is proven of where
    the two refuse or wait on input that is no stream: that is on
    test. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateZlib DeflateZlibFacts.
Require Import Resume Items.
Import ListNotations.

(** [read_code_lengths] of Milestone 2, but for symbol 16: the two more
    bits are read before the previous length is looked for. *)
Fixpoint read_code_lengths_z (fuel : nat)
    (cl : list (nat * option (list bool))) (total : nat) (done : list nat)
    (bits : list bool) : result (list nat * list bool) :=
  if length done =? total then Ok (done, bits)
  else
    match fuel with
    | 0 => Bad
    | S f =>
        let* (s, bits1) := read_symbol cl bits in
        if s <=? 15 then
          if length done <? total
          then read_code_lengths_z f cl total (done ++ [s]) bits1
          else Bad
        else if s =? 16 then
          let* (extra, bits2) := read_number 2 bits1 in
          match last_one done with
          | None => Bad
          | Some previous =>
              if length done + (3 + extra) <=? total
              then read_code_lengths_z f cl total
                     (done ++ repeat previous (3 + extra)) bits2
              else Bad
          end
        else if s =? 17 then
          let* (extra, bits2) := read_number 3 bits1 in
          if length done + (3 + extra) <=? total
          then read_code_lengths_z f cl total (done ++ repeat 0 (3 + extra))
                 bits2
          else Bad
        else if s =? 18 then
          let* (extra, bits2) := read_number 7 bits1 in
          if length done + (11 + extra) <=? total
          then read_code_lengths_z f cl total (done ++ repeat 0 (11 + extra))
                 bits2
          else Bad
        else Bad
    end.

(** [read_dynamic_codes] of Milestone 2, with the reader above,
    refusing a literal and length code in which 256 has no code, and
    waiting, where no symbol of the code for the code lengths has a
    code, for a bit for each code length declared. *)
Definition read_dynamic_codes_z (how : checks) (bits : list bool)
  : result (list nat * list nat * list bool) :=
  let* (hlit, bits1) := read_number 5 bits in
  let* (hdist, bits2) := read_number 5 bits1 in
  let* (hclen, bits3) := read_number 4 bits2 in
  if (286 <? hlit + 257) || (distance_code_limit how <? hdist + 1) then Bad
  else
    let* (given, bits4) := read_numbers 3 (hclen + 4) bits3 in
    let cl := code_length_code given in
    if fullb 7 cl then
      let* (lens, bits5) :=
        read_code_lengths_z (S (length bits4)) (code_table cl)
          (hlit + hdist + 258) [] bits4 in
      let litlen := firstn (hlit + 257) lens in
      let dist := skipn (hlit + 257) lens in
      if nth 256 litlen 0 =? 0 then Bad
      else if check_literal_code how litlen && check_distance_code how dist
      then Ok (litlen, dist, bits5)
      else Bad
    else if forallb (Nat.eqb 0) given then
      if length bits4 <? hlit + hdist + 258 then Short else Bad
    else Bad.

(** The symbol of a distance, read as zlib reads it.  [read_symbol]
    refuses with no bits at all when the code has no symbol in it.
    zlib looks in a table and needs a bit to look with, so with no bit
    it waits.  With a bit, both refuse.  Whatever [read_symbol] reads,
    this reads the same. *)
Definition distance_z (table : list (nat * option (list bool)))
    (bits : list bool) : result (nat * list bool) :=
  match bits with
  | [] => match read_symbol table [] with Bad => Short | r => r end
  | _ => read_symbol table bits
  end.

Definition item_z (how : checks) (s : state) (bits : list bool)
  : result (state * list bool) :=
  match s with
  | (Tables last, out) =>
      let* (codes, middle) := read_dynamic_codes_z how bits in
      Ok ((Symbols last (code_table (fst codes)) (code_table (snd codes)),
           out), middle)
  | (Symbols last litlen dist, out) =>
      let* (s, bits1) := read_symbol litlen bits in
      if s <? 256
      then Ok ((Symbols last litlen dist, out ++ [Z.of_nat s]), bits1)
      else if s =? 256 then Ok ((after last, out), bits1)
      else
        let* (len, bits2) := read_table (length_rows how) s bits1 in
        let* (d, bits3) := distance_z dist bits2 in
        let* (distance, bits4) := read_table distance_table d bits3 in
        if (distance <=? Z.of_nat (length out))%Z
        then Ok ((Symbols last litlen dist,
                  copy out (Z.to_nat distance) (Z.to_nat len)), bits4)
        else Bad
  | _ => item how s bits
  end.

(** ** What it reads, the other reads the same way *)

Lemma read_code_lengths_z_ok cl total : forall fuel done bits x,
  read_code_lengths_z fuel cl total done bits = Ok x ->
  read_code_lengths fuel cl total done bits = Ok x.
Proof.
  induction fuel as [|f IH]; intros done bits x;
    cbn [read_code_lengths_z read_code_lengths];
    (destruct (length done =? total); [exact (fun H => H)|]);
    [exact (fun H => H)|].
  destruct (read_symbol cl bits) as [[s bits1]| |]; cbn [bind];
    [|discriminate|discriminate].
  destruct (s <=? 15).
  { destruct (length done <? total); [apply IH | exact (fun H => H)]. }
  destruct (s =? 16).
  { destruct (read_number 2 bits1) as [[extra bits2]| |]; cbn [bind];
      [|discriminate|discriminate].
    destruct (last_one done) as [previous|]; [|discriminate].
    destruct (length done + (3 + extra) <=? total);
      [apply IH | exact (fun H => H)]. }
  destruct (s =? 17).
  { destruct (read_number 3 bits1) as [[extra bits2]| |]; cbn [bind];
      [|discriminate|discriminate].
    destruct (length done + (3 + extra) <=? total);
      [apply IH | exact (fun H => H)]. }
  destruct (s =? 18); [|exact (fun H => H)].
  destruct (read_number 7 bits1) as [[extra bits2]| |]; cbn [bind];
    [|discriminate|discriminate].
  destruct (length done + (11 + extra) <=? total);
    [apply IH | exact (fun H => H)].
Qed.

Lemma read_dynamic_codes_z_ok how bits x :
  read_dynamic_codes_z how bits = Ok x -> read_dynamic_codes how bits = Ok x.
Proof.
  unfold read_dynamic_codes_z, read_dynamic_codes.
  destruct (read_number 5 bits) as [[hlit bits1]| |]; cbn [bind];
    [|discriminate|discriminate].
  destruct (read_number 5 bits1) as [[hdist bits2]| |]; cbn [bind];
    [|discriminate|discriminate].
  destruct (read_number 4 bits2) as [[hclen bits3]| |]; cbn [bind];
    [|discriminate|discriminate].
  destruct ((286 <? hlit + 257) || (distance_code_limit how <? hdist + 1));
    [discriminate|].
  destruct (read_numbers 3 (hclen + 4) bits3) as [[given bits4]| |];
    cbn [bind]; [|discriminate|discriminate].
  cbv zeta.
  destruct (fullb 7 (code_length_code given));
    [|destruct (forallb (Nat.eqb 0) given);
      [destruct (_ <? _)|]; discriminate].
  destruct (read_code_lengths_z (S (length bits4))
              (code_table (code_length_code given)) (hlit + hdist + 258) []
              bits4) as [[lens bits5]| |] eqn:E; cbn [bind];
    [|discriminate|discriminate].
  rewrite (read_code_lengths_z_ok _ _ _ _ _ _ E). cbn [bind].
  destruct (nth 256 (firstn (hlit + 257) lens) 0 =? 0); [discriminate|].
  exact (fun H => H).
Qed.

Lemma distance_z_ok table bits x :
  distance_z table bits = Ok x <-> read_symbol table bits = Ok x.
Proof.
  destruct bits; [|reflexivity].
  unfold distance_z. destruct (read_symbol table []); split; congruence.
Qed.

(** Where the two differ, this one waits and the other refuses. *)
Lemma distance_z_or table bits :
  distance_z table bits = read_symbol table bits \/
  (distance_z table bits = Short /\ read_symbol table bits = Bad /\ bits = []).
Proof.
  destruct bits; [|now left].
  unfold distance_z. destruct (read_symbol table []); auto.
Qed.

Theorem item_z_ok how s bits x :
  item_z how s bits = Ok x -> item how s bits = Ok x.
Proof.
  destruct s as [p out].
  destruct p as [|last|last todo|last|last litlen dist|];
    try exact (fun H => H).
  - cbn [item_z item].
    destruct (read_dynamic_codes_z how bits) as [[codes middle]| |] eqn:E;
      cbn [bind]; [|discriminate|discriminate].
    rewrite (read_dynamic_codes_z_ok _ _ _ E). exact (fun H => H).
  - cbn [item_z item].
    destruct (read_symbol litlen bits) as [[sym bits1]| |]; cbn [bind];
      [|discriminate|discriminate].
    destruct (sym <? 256); [exact (fun H => H)|].
    destruct (sym =? 256); [exact (fun H => H)|].
    destruct (read_table (length_rows how) sym bits1) as [[len bits2]| |];
      cbn [bind]; [|discriminate|discriminate].
    destruct (distance_z dist bits2) as [[d bits3]| |] eqn:E; cbn [bind];
      [|discriminate|discriminate].
    apply distance_z_ok in E. rewrite E. exact (fun H => H).
Qed.

(** But for the head of a dynamic block, what the other reads, it reads
    the same way. *)
Theorem item_ok_z how s bits x :
  (forall last, fst s <> Tables last) ->
  item how s bits = Ok x -> item_z how s bits = Ok x.
Proof.
  destruct s as [p out]. cbn [fst].
  destruct p as [|last|last todo|last|last litlen dist|]; intro NT;
    try exact (fun H => H); [now destruct (NT last)|].
  cbn [item_z item].
  destruct (read_symbol litlen bits) as [[sym bits1]| |]; cbn [bind];
    try exact (fun H => H).
  destruct (sym <? 256); [exact (fun H => H)|].
  destruct (sym =? 256); [exact (fun H => H)|].
  destruct (read_table (length_rows how) sym bits1) as [[len bits2]| |];
    cbn [bind]; try exact (fun H => H).
  destruct (read_symbol dist bits2) as [[d bits3]| |] eqn:E; cbn [bind];
    [|discriminate|discriminate].
  apply distance_z_ok in E. rewrite E. exact (fun H => H).
Qed.

(** What it refuses, the other refuses. *)
Theorem item_z_bad how s bits :
  (forall last, fst s <> Tables last) ->
  item_z how s bits = Bad -> item how s bits = Bad.
Proof.
  destruct s as [p out]. cbn [fst].
  destruct p as [|last|last todo|last|last litlen dist|]; intro NT;
    try exact (fun H => H); [now destruct (NT last)|].
  cbn [item_z item].
  destruct (read_symbol litlen bits) as [[sym bits1]| |]; cbn [bind];
    try exact (fun H => H).
  destruct (sym <? 256); [exact (fun H => H)|].
  destruct (sym =? 256); [exact (fun H => H)|].
  destruct (read_table (length_rows how) sym bits1) as [[len bits2]| |];
    cbn [bind]; try exact (fun H => H).
  destruct (distance_z_or dist bits2) as [-> | [-> _]];
    [exact (fun H => H) | discriminate].
Qed.

(** Items read with zlib's timing are items read. *)
Theorem reads_z_reads how s bits s' rest :
  Resume.reads ended (item_z how) s bits s' rest ->
  Resume.reads ended (item how) s bits s' rest.
Proof.
  induction 1 as [|s bits sa ba s1 bits1 E I R IH]; [constructor|].
  eapply reads_one; [exact E | exact (item_z_ok _ _ _ _ I) | exact IH].
Qed.

(** So a run with zlib's timing that reaches the end of the stream is a
    run of the decoder of [Items.v], to the same data. *)
Theorem done_z_done how s bits s' rest :
  Resume.run ended (item_z how) s bits Done s' rest ->
  Resume.run ended (item how) s bits Done s' rest.
Proof.
  intros [R St]. split; [exact (reads_z_reads _ _ _ _ _ R) | exact St].
Qed.

(** ** The fourth timing, computed

    A code with no symbol in it: the lengths of two symbols, both
    nought.  With no bit the reader waits, and with either bit it
    refuses. *)
Example no_distance_code_waits :
  let t := code_table [0; 0] in
  (distance_z t [], distance_z t [false], distance_z t [true],
   read_symbol t [])
  = (Short, Bad, Bad, Bad).
Proof. vm_compute. reflexivity. Qed.

(** ** The third timing, computed

    A dynamic block whose code for the code lengths has no code in it.
    The first block declares 258 code lengths, after 29 bits of the
    stream: 287 bits, which the 36th byte completes.  The second
    declares 260: 289 bits, which the 37th byte completes.  zlib waits
    on 35 bytes of the first and refuses on 36, and waits on 36 of the
    second and refuses on 37.  The bits here are those after the three
    that begin the block. *)
Example empty_code_refused_on_time :
  let after bytes := skipn 3 (bits_of_bytes bytes) in
  (read_dynamic_codes_z zlib_checks (after (5%Z :: repeat 0%Z 34)),
   read_dynamic_codes_z zlib_checks (after (5%Z :: repeat 0%Z 35)),
   read_dynamic_codes_z zlib_checks (after (21%Z :: repeat 0%Z 35)),
   read_dynamic_codes_z zlib_checks (after (21%Z :: repeat 0%Z 36)))
  = (Short, Bad, Short, Bad).
Proof. vm_compute. reflexivity. Qed.
