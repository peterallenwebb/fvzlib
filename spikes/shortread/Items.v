(** * A Deflate decoder that reads an item at a time

    An exploration for step 4 of the design of Milestone 4.  Nothing
    here is trusted text, and nothing here is about zlib's C.

    The readers of the Milestone 2 decoder, [DeflateDecode.v], put
    together so that one item is read at a time.  [Resume.v] then says
    that it can stop at a short read and go on.  This file shows that the
    readers meet what [Resume.v] asks, and that the decoder made this way
    ends as the Milestone 2 decoder does.

    Raw Deflate only.  No room: the output is a list that grows.  The
    items are larger than zlib's in two places, and that is said where
    they are defined. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateCodeFacts DeflateZlib DeflateZlibFacts
  DeflateDecodeComplete DeflateDecodeContinued.
Require Import Resume.
Import ListNotations.

(** ** Where the decoder is

    - [Block]: before the three bits that start a block.
    - [Lengths]: in a stored block, before its length and the length's
      complement.
    - [Data]: in a stored block, with [todo] bytes of data to come.
    - [Tables]: in a dynamic block, before its two codes.
    - [Symbols]: in compressed data, before a symbol.  It holds the
      block's two codes as tables, made once when the block is entered.
    - [End]: past the last block. *)
Inductive place : Type :=
| Block
| Lengths (last : bool)
| Data (last : bool) (todo : nat)
| Tables (last : bool)
| Symbols (last : bool) (litlen dist : list (nat * option (list bool)))
| End.

(** The decoder's state: where it is, and the data so far. *)
Definition state : Type := (place * list Z)%type.

Definition after (last : bool) : place := if last then End else Block.

Definition data_next (last : bool) (todo : nat) : place :=
  match todo with
  | 0 => after last
  | _ => Data last todo
  end.

Definition ended (s : state) : bool :=
  match fst s with
  | End => true
  | _ => false
  end.

(** ** One item

    Each case is the Milestone 2 decoder's own reading of that part, cut
    off where the decoder would go round again.

    Two items are larger than zlib's.  zlib can stop and go on within
    the head of a dynamic block, and between a length and its distance.
    Here each is one item, read again from its start. *)
Definition item (how : checks) (s : state) (bits : list bool)
  : result (state * list bool) :=
  match s with
  | (Block, out) =>
      match bits with
      | [] => Short
      | last :: bits1 =>
          let* (btype, bits2) := read_number 2 bits1 in
          match btype with
          | 0 => Ok ((Lengths last, out), bits2)
          | 1 => Ok ((Symbols last fixed_litlen_table fixed_dist_table, out),
                     bits2)
          | 2 => Ok ((Tables last, out), bits2)
          | _ => Bad
          end
      end
  | (Lengths last, out) =>
      let aligned := skipn (length bits mod 8) bits in
      let* (len, bits1) := read_number 16 aligned in
      let* (nlen, bits2) := read_number 16 bits1 in
      if nlen =? 2 ^ 16 - 1 - len
      then Ok ((data_next last len, out), bits2)
      else Bad
  | (Data last todo, out) =>
      match todo with
      | 0 => Bad
      | S todo' =>
          let* (b, bits1) := read_number 8 bits in
          Ok ((data_next last todo', out ++ [Z.of_nat b]), bits1)
      end
  | (Tables last, out) =>
      let* (codes, middle) := read_dynamic_codes how bits in
      Ok ((Symbols last (code_table (fst codes)) (code_table (snd codes)),
           out), middle)
  | (Symbols last litlen dist, out) =>
      let* (s, bits1) := read_symbol litlen bits in
      if s <? 256
      then Ok ((Symbols last litlen dist, out ++ [Z.of_nat s]), bits1)
      else if s =? 256 then Ok ((after last, out), bits1)
      else
        let* (len, bits2) := read_table (length_rows how) s bits1 in
        let* (d, bits3) := read_symbol dist bits2 in
        let* (distance, bits4) := read_table distance_table d bits3 in
        if (distance <=? Z.of_nat (length out))%Z
        then Ok ((Symbols last litlen dist,
                  copy out (Z.to_nat distance) (Z.to_nat len)), bits4)
        else Bad
  | (End, out) => Bad
  end.

(** A table that was made from the lengths of a prefix code. *)
Definition a_table (t : list (nat * option (list bool))) : Prop :=
  exists lens, fits 15 lens /\ t = code_table lens.

(** What the readers need of a place: its tables are those of prefix
    codes, and a stored block that is still being read has data to come. *)
Definition good (s : state) : Prop :=
  match fst s with
  | Data _ todo => 0 < todo
  | Symbols _ litlen dist => a_table litlen /\ a_table dist
  | _ => True
  end.

Lemma good_after (last : bool) (out : list Z) : good (after last, out).
Proof. destruct last; exact I. Qed.

Lemma good_data_next (last : bool) (n : nat) (out : list Z) :
  good (data_next last n, out).
Proof. destruct n; [apply good_after|]. unfold good. cbn. lia. Qed.

Section Deflate.
  Variable how : checks.
  Variable r : reading.
  Hypothesis Hfollows : follows how r.
  Hypothesis Hun : unambiguous r.

  (** ** The three things [Resume.v] asks *)

  Lemma item_good s bits s' rest :
    good s -> item how s bits = Ok (s', rest) -> good s'.
  Proof.
    destruct s as [p out]. intros G H.
    destruct p as [|last|last todo|last|last litlen dist|]; cbn [item] in H.
    - destruct bits as [|last bits1]; [discriminate|].
      bind_in H x Hx. destruct x as [btype bits2]. cbv beta iota in H.
      destruct btype as [|[|[|btype]]]; inversion H; subst; clear H.
      + exact I.
      + split; [exists fixed_litlen | exists fixed_dist];
          (split; [|reflexivity]);
          [apply fixed_litlen_fits | apply fixed_dist_fits].
      + exact I.
    - cbv zeta in H. bind_in H x Hx. destruct x as [len bits1].
      cbv beta iota in H. bind_in H y Hy. destruct y as [nlen bits2].
      cbv beta iota in H.
      destruct (nlen =? 2 ^ 16 - 1 - len); inversion H; subst.
      apply good_data_next.
    - destruct todo as [|todo']; [discriminate|].
      bind_in H x Hx. destruct x as [b bits1]. cbv beta iota in H.
      inversion H; subst. apply good_data_next.
    - bind_in H x Hx. destruct x as [[litlen dist] middle].
      cbv beta iota in H. inversion H; subst; clear H. cbn [fst snd].
      apply (read_dynamic_codes_ok how r) in Hx; [|exact Hfollows].
      apply dynamic_codes_are_codes in Hx. destruct Hx as [Hl Hd].
      destruct Hun as [Hliteral [Hdistance _]].
      split; [exists litlen | exists dist]; (split; [|reflexivity]);
        [now apply Hliteral | now apply Hdistance].
    - bind_in H x Hx. destruct x as [s bits1]. cbv beta iota in H.
      destruct (s <? 256); [inversion H; subst; exact G|].
      destruct (s =? 256); [inversion H; subst; apply good_after|].
      bind_in H x Hlen. destruct x as [len bits2]. cbv beta iota in H.
      bind_in H x Hd. destruct x as [d bits3]. cbv beta iota in H.
      bind_in H x Hdistance. destruct x as [distance bits4].
      cbv beta iota in H.
      destruct (distance <=? Z.of_nat (length out))%Z; [|discriminate].
      inversion H; subst. exact G.
    - discriminate.
  Qed.

  Lemma item_kept s bits more :
    good s -> whole more ->
    kept more (item how s bits) (item how s (bits ++ more)).
  Proof.
    destruct s as [p out]. intros G W.
    destruct p as [|last|last todo|last|last litlen dist|]; cbn [item].
    - destruct bits as [|last bits1]; [exact I|]. cbn [app].
      apply kept_bind; [apply read_number_kept|]. intros btype bits2 _.
      cbv beta iota. destruct btype as [|[|[|btype]]]; reflexivity.
    - cbv zeta.
      assert (E : skipn (length (bits ++ more) mod 8) (bits ++ more)
                  = skipn (length bits mod 8) bits ++ more).
      { unfold whole in W.
        rewrite length_app, Nat.Div0.add_mod, W, Nat.add_0_r,
          Nat.Div0.mod_mod, skipn_app.
        pose proof (Nat.Div0.mod_le (length bits) 8) as Hle.
        replace (length bits mod 8 - length bits) with 0 by lia.
        now rewrite skipn_O. }
      rewrite ?E.
      apply kept_bind; [apply read_number_kept|]. intros len bits1 _.
      cbv beta iota.
      apply kept_bind; [apply read_number_kept|]. intros nlen bits2 _.
      cbv beta iota.
      destruct (nlen =? 2 ^ 16 - 1 - len); reflexivity.
    - destruct todo as [|todo']; [reflexivity|].
      apply kept_bind; [apply read_number_kept|]. intros b bits1 _.
      reflexivity.
    - apply kept_bind; [apply read_dynamic_codes_kept|].
      intros [litlen dist] middle _. reflexivity.
    - change (a_table litlen /\ a_table dist) in G.
      destruct G as [[ll [Hl ->]] [dl [Hd ->]]].
      apply kept_bind; [now apply read_symbol_kept with (max := 15)|].
      intros s bits1 _. cbv beta iota.
      destruct (s <? 256); [reflexivity|].
      destruct (s =? 256); [reflexivity|].
      apply kept_bind; [apply read_table_kept|].
      intros len bits2 _. cbv beta iota.
      apply kept_bind; [now apply read_symbol_kept with (max := 15)|].
      intros d bits3 _. cbv beta iota.
      apply kept_bind; [apply read_table_kept|].
      intros distance bits4 _. cbv beta iota.
      destruct (distance <=? Z.of_nat (length out))%Z; reflexivity.
    - reflexivity.
  Qed.

  Lemma read_number_uses (width : nat) (bits : list bool) (n : nat)
      (rest : list bool) :
    read_number width bits = Ok (n, rest) ->
    length bits = width + length rest.
  Proof.
    intro H. apply read_number_ok in H. destruct H as [_ ->].
    now rewrite length_app, number_bits_length.
  Qed.

  (** Every item uses at least one bit. *)
  Lemma item_shorter s bits s' rest :
    good s -> item how s bits = Ok (s', rest) -> length rest < length bits.
  Proof.
    destruct s as [p out]. intros G H.
    destruct p as [|last|last todo|last|last litlen dist|]; cbn [item] in H.
    - destruct bits as [|last bits1]; [discriminate|].
      bind_in H x Hx. destruct x as [btype bits2]. cbv beta iota in H.
      apply read_number_uses in Hx. cbn [length].
      destruct btype as [|[|[|btype]]]; inversion H; subst; lia.
    - cbv zeta in H. bind_in H x Hx. destruct x as [len bits1].
      cbv beta iota in H. bind_in H y Hy. destruct y as [nlen bits2].
      cbv beta iota in H.
      apply read_number_uses in Hx, Hy. rewrite ?length_skipn in Hx.
      destruct (nlen =? 2 ^ 16 - 1 - len); inversion H; subst. lia.
    - destruct todo as [|todo']; [discriminate|].
      bind_in H x Hx. destruct x as [b bits1]. cbv beta iota in H.
      apply read_number_uses in Hx. inversion H; subst. lia.
    - bind_in H x Hx. destruct x as [[litlen dist] middle].
      cbv beta iota in H. inversion H; subst; clear H.
      apply (read_dynamic_codes_ok how r) in Hx; [|exact Hfollows].
      destruct Hx as [hlit hdist hclen given bits' lens rest' Hlit Hdist
                        Hmost Hclen Hcount Hgiven Hcl Hlens Hfull Hdistance].
      apply code_lengths_frame in Hlens. destruct Hlens as [used [-> _]].
      rewrite !length_app, !number_bits_length. lia.
    - change (a_table litlen /\ a_table dist) in G.
      destruct G as [[ll [Hl ->]] [dl [Hd' ->]]].
      bind_in H x Hx. destruct x as [s bits1]. cbv beta iota in H.
      apply read_symbol_shorter in Hx.
      destruct (s <? 256); [inversion H; subst; exact Hx|].
      destruct (s =? 256); [inversion H; subst; exact Hx|].
      bind_in H x Hlen. destruct x as [len bits2]. cbv beta iota in H.
      bind_in H x Hd. destruct x as [d bits3]. cbv beta iota in H.
      bind_in H x Hdistance. destruct x as [distance bits4].
      cbv beta iota in H.
      apply read_table_shorter in Hlen. apply read_symbol_shorter in Hd.
      apply read_table_shorter in Hdistance.
      destruct (distance <=? Z.of_nat (length out))%Z; [|discriminate].
      inversion H; subst. lia.
    - discriminate.
  Qed.

  (** ** What [Resume.v] then gives *)

  Definition reads := Resume.reads ended (item how).
  Definition stopped := Resume.stopped ended (item how).
  Definition run := Resume.run ended (item how).
  Definition fed := Resume.fed ended (item how).

  Definition deflate_taken_up :=
    taken_up good ended (item how) item_good item_kept.
  Definition deflate_same_end :=
    same_end good ended (item how) item_good item_kept.
  Definition deflate_whole_fed :=
    whole_fed good ended (item how) item_good item_kept item_shorter.
  Definition deflate_fed_whole :=
    fed_whole good ended (item how) item_good item_kept.
  Definition deflate_run_one := run_one ended (item how).

  Lemma reads_shorter s bits s' rest :
    good s -> reads s bits s' rest -> length rest <= length bits.
  Proof.
    intros G H. induction H as [|s bits sa ba s1 bits1 E I R IH]; [lia|].
    pose proof (item_shorter _ _ _ _ G I) as Sh.
    specialize (IH (item_good _ _ _ _ G I)). lia.
  Qed.

  (** An item is read only short of the end. *)
  Lemma not_ended s bits x : item how s bits = Ok x -> ended s = false.
  Proof. destruct s as [[] out]; intro H; (reflexivity || discriminate). Qed.

  Lemma one_then s bits s1 bits1 s2 bits2 :
    item how s bits = Ok (s1, bits1) ->
    reads s1 bits1 s2 bits2 -> reads s bits s2 bits2.
  Proof.
    intros I R.
    exact (reads_one ended (item how) _ _ _ _ _ _ (not_ended _ _ _ I) I R).
  Qed.

  (** What it is to stop short of the end: a place and bits at which the
      next item wants bits, or is refused. *)
  Definition stops (how' : stop) (s : state) (bits : list bool) : Prop :=
    exists s' rest, reads s bits s' rest /\ stopped s' rest how'.

  Lemma stops_here how' s bits :
    stopped s bits how' -> stops how' s bits.
  Proof. intro H. exists s, bits. split; [constructor | exact H]. Qed.

  Lemma stops_after how' s bits s1 bits1 :
    item how s bits = Ok (s1, bits1) ->
    stops how' s1 bits1 -> stops how' s bits.
  Proof.
    intros I [s' [rest [R St]]]. exists s', rest.
    split; [exact (one_then _ _ _ _ _ _ I R) | exact St].
  Qed.

  Lemma stops_later how' s bits s1 bits1 :
    reads s bits s1 bits1 -> stops how' s1 bits1 -> stops how' s bits.
  Proof.
    intros R [s' [rest [R' St]]]. exists s', rest.
    split; [|exact St].
    exact (reads_trans ended (item how) _ _ _ _ _ _ R R').
  Qed.

  (** ** Compressed data: the Milestone 2 decoder, an item at a time *)

  (** One round of [decode_compressed] is one item. *)
  Lemma compressed_round last litlen dist f bits out :
    decode_compressed how (S f) litlen dist bits out
    = match item how (Symbols last litlen dist, out) bits with
      | Ok ((Symbols _ _ _, out1), bits1) =>
          decode_compressed how f litlen dist bits1 out1
      | Ok ((_, out1), bits1) => Ok (out1, bits1)
      | Short => Short
      | Bad => Bad
      end.
  Proof.
    cbn [decode_compressed item].
    destruct (read_symbol litlen bits) as [[s bits1]| |];
      cbn [bind]; [|reflexivity|reflexivity].
    destruct (s <? 256); [reflexivity|].
    destruct (s =? 256); [destruct last; reflexivity|].
    destruct (read_table (length_rows how) s bits1) as [[len bits2]| |];
      cbn [bind]; [|reflexivity|reflexivity].
    destruct (read_symbol dist bits2) as [[d bits3]| |];
      cbn [bind]; [|reflexivity|reflexivity].
    destruct (read_table distance_table d bits3) as [[distance bits4]| |];
      cbn [bind]; [|reflexivity|reflexivity].
    destruct (distance <=? Z.of_nat (length out))%Z; reflexivity.
  Qed.

  (** An item of compressed data stays in the block or leaves it. *)
  Lemma symbols_item_place last litlen dist out bits p out1 bits1 :
    item how (Symbols last litlen dist, out) bits = Ok ((p, out1), bits1) ->
    p = Symbols last litlen dist \/ p = after last.
  Proof.
    cbn [item]. intro H.
    bind_in H x Hx. destruct x as [s b1]. cbv beta iota in H.
    destruct (s <? 256); [inversion H; auto|].
    destruct (s =? 256); [inversion H; auto|].
    bind_in H x Hlen. destruct x as [len b2]. cbv beta iota in H.
    bind_in H x Hd. destruct x as [d b3]. cbv beta iota in H.
    bind_in H x Hdistance. destruct x as [distance b4]. cbv beta iota in H.
    destruct (distance <=? Z.of_nat (length out))%Z; [|discriminate].
    inversion H; auto.
  Qed.

  Lemma compressed_reads last litlen dist :
    a_table litlen -> a_table dist ->
    forall fuel bits out,
    match decode_compressed how fuel litlen dist bits out with
    | Ok (out', rest) =>
        reads (Symbols last litlen dist, out) bits (after last, out') rest
    | Short => stops Wants (Symbols last litlen dist, out) bits
    | Bad => length bits < fuel ->
             stops Refused (Symbols last litlen dist, out) bits
    end.
  Proof.
    intros Tl Td.
    assert (G : forall out, good (Symbols last litlen dist, out))
      by (intro; split; assumption).
    induction fuel as [|f IH]; intros bits out; [cbn; lia|].
    rewrite (compressed_round last).
    destruct (item how (Symbols last litlen dist, out) bits)
      as [[[p out1] bits1]| |] eqn:I.
    - destruct (symbols_item_place _ _ _ _ _ _ _ _ I) as [-> | ->].
      + specialize (IH bits1 out1).
        destruct (decode_compressed how f litlen dist bits1 out1)
          as [[out' rest]| |].
        * exact (one_then _ _ _ _ _ _ I IH).
        * exact (stops_after _ _ _ _ _ I IH).
        * intro L. pose proof (item_shorter _ _ _ _ (G out) I) as Sh.
          apply (stops_after _ _ _ _ _ I). apply IH. lia.
      + assert (R : reads (Symbols last litlen dist, out) bits
                      (after last, out1) bits1)
          by exact (one_then _ _ _ _ _ _ I
                      (reads_none ended (item how) _ _)).
        destruct last; exact R.
    - apply stops_here. now split.
    - intros _. apply stops_here. now split.
  Qed.

  (** ** Stored blocks *)

  Lemma data_reads last : forall n bits out,
    8 * n <= length bits ->
    reads (data_next last n, out) bits
      (after last, out ++ bytes_of_bits n bits) (skipn (8 * n) bits).
  Proof.
    induction n as [|n IH]; intros bits out L.
    { cbn [data_next bytes_of_bits Nat.mul skipn]. rewrite app_nil_r.
      constructor. }
    assert (I : item how (Data last (S n), out) bits
                = Ok ((data_next last n,
                       out ++ [Z.of_nat (value_of (firstn 8 bits))]),
                      skipn 8 bits)).
    { cbn [item]. unfold read_number.
      assert (E : (length bits <? 8) = false) by (apply Nat.ltb_ge; lia).
      rewrite E. reflexivity. }
    change (data_next last (S n)) with (Data last (S n)).
    apply (one_then _ bits _ (skipn 8 bits) _ _ I).
    specialize (IH (skipn 8 bits)
                  (out ++ [Z.of_nat (value_of (firstn 8 bits))])).
    cbn [bytes_of_bits].
    replace (8 * S n) with (8 * n + 8) by lia.
    rewrite <- skipn_skipn, <- app_assoc in *. cbn [app] in IH.
    apply IH. rewrite length_skipn. lia.
  Qed.

  Lemma data_short last : forall n bits out,
    length bits < 8 * n ->
    stops Wants (data_next last n, out) bits.
  Proof.
    induction n as [|n IH]; intros bits out L; [lia|].
    change (data_next last (S n)) with (Data last (S n)).
    destruct (length bits <? 8) eqn:E.
    - apply stops_here. split; [reflexivity|].
      cbn [item]. unfold read_number. rewrite E. reflexivity.
    - apply Nat.ltb_ge in E.
      assert (I : item how (Data last (S n), out) bits
                  = Ok ((data_next last n,
                         out ++ [Z.of_nat (value_of (firstn 8 bits))]),
                        skipn 8 bits)).
      { cbn [item]. unfold read_number.
        assert (E' : (length bits <? 8) = false) by (apply Nat.ltb_ge; lia).
        rewrite E'. reflexivity. }
      apply (stops_after _ _ bits _ (skipn 8 bits) I).
      apply IH. rewrite length_skipn. lia.
  Qed.

  Lemma stored_reads last bits out :
    match decode_stored bits with
    | Ok (data, rest) =>
        reads (Lengths last, out) bits (after last, out ++ data) rest
    | Short => stops Wants (Lengths last, out) bits
    | Bad => stops Refused (Lengths last, out) bits
    end.
  Proof.
    unfold decode_stored. cbv zeta.
    destruct (read_number 16 (skipn (length bits mod 8) bits))
      as [[len bits1]| |] eqn:E1; cbn [bind].
    2: { apply stops_here. split; [reflexivity|].
         cbn [item]. cbv zeta. rewrite E1. reflexivity. }
    2: { apply stops_here. split; [reflexivity|].
         cbn [item]. cbv zeta. rewrite E1. reflexivity. }
    destruct (read_number 16 bits1) as [[nlen bits2]| |] eqn:E2; cbn [bind].
    2: { apply stops_here. split; [reflexivity|].
         cbn [item]. cbv zeta. rewrite E1. cbn [bind]. rewrite E2.
         reflexivity. }
    2: { apply stops_here. split; [reflexivity|].
         cbn [item]. cbv zeta. rewrite E1. cbn [bind]. rewrite E2.
         reflexivity. }
    destruct (nlen =? 2 ^ 16 - 1 - len) eqn:C.
    2: { apply stops_here. split; [reflexivity|].
         cbn [item]. cbv zeta. rewrite E1. cbn [bind]. rewrite E2.
         cbn [bind]. rewrite C. reflexivity. }
    assert (I : item how (Lengths last, out) bits
                = Ok ((data_next last len, out), bits2)).
    { cbn [item]. cbv zeta. rewrite E1. cbn [bind]. rewrite E2.
      cbn [bind]. rewrite C. reflexivity. }
    destruct (length bits2 <? 8 * len) eqn:L.
    - apply Nat.ltb_lt in L.
      apply (stops_after _ _ bits _ bits2 I).
      now apply data_short.
    - apply Nat.ltb_ge in L.
      apply (one_then _ bits _ bits2 _ _ I).
      now apply data_reads.
  Qed.

  (** ** A block *)

  (** Where the three bits of a block's start lead. *)
  Definition entered (last : bool) (btype : nat) : place :=
    match btype with
    | 0 => Lengths last
    | 1 => Symbols last fixed_litlen_table fixed_dist_table
    | _ => Tables last
    end.

  Lemma entered_reads last btype bits out :
    btype < 3 ->
    match decode_block_body how btype bits out with
    | Ok (out', rest) => reads (entered last btype, out) bits (after last, out') rest
    | Short => stops Wants (entered last btype, out) bits
    | Bad => stops Refused (entered last btype, out) bits
    end.
  Proof.
    intro B. destruct btype as [|[|[|btype]]]; [| | |lia];
      cbn [decode_block_body entered].
    - pose proof (stored_reads last bits out) as H.
      destruct (decode_stored bits) as [[data rest]| |]; cbn [bind]; exact H.
    - assert (Tl : a_table fixed_litlen_table)
        by (exists fixed_litlen; split;
            [apply fixed_litlen_fits | reflexivity]).
      assert (Td : a_table fixed_dist_table)
        by (exists fixed_dist; split; [apply fixed_dist_fits | reflexivity]).
      pose proof (compressed_reads last _ _ Tl Td
                    (S (length bits)) bits out) as H.
      destruct (decode_compressed how (S (length bits))
                  fixed_litlen_table fixed_dist_table bits out)
        as [[out' rest]| |]; [exact H | exact H | apply H; lia].
    - destruct (read_dynamic_codes how bits) as [[[litlen dist] middle]| |]
        eqn:E; cbn [bind].
      2: { apply stops_here. split; [reflexivity|].
           cbn [item]. rewrite E. reflexivity. }
      2: { apply stops_here. split; [reflexivity|].
           cbn [item]. rewrite E. reflexivity. }
      cbn [fst snd].
      assert (I : item how (Tables last, out) bits
                  = Ok ((Symbols last (code_table litlen) (code_table dist),
                         out), middle)).
      { cbn [item]. rewrite E. reflexivity. }
      assert (G : good (Symbols last (code_table litlen) (code_table dist),
                        out))
        by exact (item_good (Tables last, out) _ _ _ Logic.I I).
      destruct G as [Tl Td].
      pose proof (compressed_reads last _ _ Tl Td (S (length middle))
                    middle out) as H.
      destruct (decode_compressed how (S (length middle)) (code_table litlen)
                  (code_table dist) middle out) as [[out' rest]| |].
      + now apply (one_then _ bits _ middle _ _ I).
      + now apply (stops_after _ _ bits _ middle I).
      + apply (stops_after _ _ bits _ middle I). apply H. lia.
  Qed.

  (** ** The blocks *)

  Lemma blocks_reads : forall fuel bits out,
    match decode_blocks how fuel bits out with
    | Ok (out', rest) => reads (Block, out) bits (End, out') rest
    | Short => stops Wants (Block, out) bits
    | Bad => length bits < fuel -> stops Refused (Block, out) bits
    end.
  Proof.
    induction fuel as [|f IH]; intros bits out; [cbn; lia|].
    cbn [decode_blocks].
    destruct bits as [|final bits1].
    { apply stops_here. split; reflexivity. }
    destruct (read_number 2 bits1) as [[btype bits2]| |] eqn:E; cbn [bind].
    2: { apply stops_here. split; [reflexivity|].
         cbn [item]. rewrite E. reflexivity. }
    2: { intros _. apply stops_here. split; [reflexivity|].
         cbn [item]. rewrite E. reflexivity. }
    destruct (Nat.lt_ge_cases btype 3) as [B | B].
    2: { assert (D : decode_block_body how btype bits2 out = Bad)
           by (destruct btype as [|[|[|btype]]]; [lia | lia | lia | reflexivity]).
         rewrite D. cbn [bind]. intros _. apply stops_here.
         split; [reflexivity|]. cbn [item]. rewrite E. cbn [bind].
         destruct btype as [|[|[|btype]]]; [lia | lia | lia | reflexivity]. }
    assert (I : item how (Block, out) (final :: bits1)
                = Ok ((entered final btype, out), bits2)).
    { cbn [item]. rewrite E. cbn [bind].
      destruct btype as [|[|[|btype]]]; [reflexivity | reflexivity
                                         | reflexivity | lia]. }
    pose proof (entered_reads final btype bits2 out B) as H.
    destruct (decode_block_body how btype bits2 out) as [[out' rest]| |];
      cbn [bind].
    2: { now apply (stops_after _ _ (final :: bits1) _ bits2 I). }
    2: { intros _.
         now apply (stops_after _ _ (final :: bits1) _ bits2 I). }
    assert (R : reads (Block, out) (final :: bits1) (after final, out') rest)
      by now apply (one_then _ (final :: bits1) _ bits2 _ _ I).
    destruct final; [exact R|]. cbn [after] in R.
    specialize (IH rest out').
    destruct (decode_blocks how f rest out') as [[out'' rest']| |].
    - exact (reads_trans ended (item how) _ _ _ _ _ _ R IH).
    - now apply (stops_later _ _ _ _ _ R).
    - intro L. apply (stops_later _ _ _ _ _ R). apply IH.
      pose proof (item_shorter (Block, out) _ _ _ Logic.I I) as Sh.
      apply reads_shorter in H;
        [|exact (item_good (Block, out) _ _ _ Logic.I I)].
      cbn [length] in *. lia.
  Qed.

  (** ** The decoder of Milestone 2, and bytes given in pieces *)

  Lemma bits_of_bytes_concat (pieces : list (list Z)) :
    bits_of_bytes (concat pieces) = concat (map bits_of_bytes pieces).
  Proof.
    induction pieces as [|p ps IH]; [reflexivity|].
    cbn [concat map]. now rewrite bits_of_bytes_app, IH.
  Qed.

  Lemma whole_bytes (bytes : list Z) : whole (bits_of_bytes bytes).
  Proof.
    unfold whole. rewrite bits_of_bytes_length, Nat.mul_comm.
    apply Nat.Div0.mod_mul.
  Qed.

  (** All the bytes at once: the decoder that reads an item at a time
      stops as the Milestone 2 decoder answers. *)
  Theorem whole_agrees (bytes : list Z) :
    forallb is_byteb bytes = true ->
    match inflate_as how bytes with
    | Decoded data used =>
        exists rest,
          run (Block, []) (bits_of_bytes bytes) Done (End, data) rest /\
          used = length bytes - length rest / 8
    | Incomplete =>
        exists s' rest, run (Block, []) (bits_of_bytes bytes) Wants s' rest
    | Invalid =>
        exists s' rest, run (Block, []) (bits_of_bytes bytes) Refused s' rest
    end.
  Proof.
    intro Hb. unfold inflate_as. rewrite Hb.
    pose proof (blocks_reads (S (length bytes * 8)) (bits_of_bytes bytes) [])
      as H.
    destruct (decode_blocks how (S (length bytes * 8)) (bits_of_bytes bytes)
                []) as [[data rest]| |].
    - exists rest. split; [|reflexivity]. split; [exact H | reflexivity].
    - exact H.
    - apply H. rewrite bits_of_bytes_length. lia.
  Qed.

  (** The bytes in pieces: one call for each piece, each call reading
      until an item is short.  The calls end as the Milestone 2 decoder
      answers for all the bytes. *)
  Theorem pieces_agree (pieces : list (list Z)) :
    pieces <> [] ->
    forallb is_byteb (concat pieces) = true ->
    match inflate_as how (concat pieces) with
    | Decoded data used =>
        exists rest,
          fed (Block, []) [] (map bits_of_bytes pieces) Done (End, data) rest
          /\ used = length (concat pieces) - length rest / 8
    | Incomplete =>
        exists s' rest,
          fed (Block, []) [] (map bits_of_bytes pieces) Wants s' rest
    | Invalid =>
        exists s' rest,
          fed (Block, []) [] (map bits_of_bytes pieces) Refused s' rest
    end.
  Proof.
    intros N Hb. pose proof (whole_agrees (concat pieces) Hb) as H.
    assert (W : Forall whole (map bits_of_bytes pieces)).
    { apply Forall_map, Forall_forall. intros p _. apply whole_bytes. }
    assert (N' : map bits_of_bytes pieces <> [])
      by (destruct pieces; [congruence | discriminate]).
    assert (G : good (Block, [])) by exact I.
    rewrite bits_of_bytes_concat in H.
    destruct (inflate_as how (concat pieces)) as [data used| |].
    - destruct H as [rest [R U]]. exists rest. split; [|exact U].
      now apply deflate_whole_fed.
    - destruct H as [s' [rest R]]. exists s', rest.
      now apply deflate_whole_fed.
    - destruct H as [s' [rest R]]. exists s', rest.
      now apply deflate_whole_fed.
  Qed.
End Deflate.

(** For the two readings of the project. *)
Definition rfc_pieces_agree :=
  pieces_agree rfc_checks rfc_1951 rfc_checks_follow rfc_unambiguous.
Definition zlib_pieces_agree :=
  pieces_agree zlib_checks zlib_1_4 zlib_checks_follow zlib_unambiguous.
