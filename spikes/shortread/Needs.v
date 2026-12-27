(** * A reader that says "short" needs more bits than it was given

    Milestone 2 proves that a reader which answers "ok" or "bad" for
    some bits answers the same when more bits come after them, and
    says nothing of "short": [DeflateDecodeContinued.v].  A decoder
    that is called again and again needs one thing more of "short":

    **if a reader says "short" for some bits, and reads an item when
    more bits come after them, then that item uses all the bits there
    were, and at least one of the new ones.**

    So a reader does not wait for bits it will not use.  That is what
    lets a call give back to its caller every byte it did not need:
    [CallTook.v].

    It is proven of each reader of the Milestone 2 decoder that the
    item-at-a-time decoder uses, and of the item of [Items.v] and of
    [Timing.v].  For the head of a dynamic block it is not proven
    reader by reader: Milestone 2 has that the head, read once, is read
    the same whatever follows the bits it used, and that is enough.

    Nothing here is trusted text, and no file of Milestone 2 is
    changed. *)
From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateCodeFacts DeflateZlib DeflateZlibFacts
  DeflateDecodeComplete DeflateDecodeContinued.
Require Import Resume Items Timing.
Import ListNotations.

(** [needs more r r']: [r] is what a reader answered for some bits, and
    [r'] what it answered for those bits with [more] after them.  If
    the first is "short" and the second reads something, what is left
    is less than [more]. *)
Definition needs {A : Type} (more : list bool)
    (r r' : result (A * list bool)) : Prop :=
  r = Short -> forall x rest, r' = Ok (x, rest) -> length rest < length more.

(** One step after another.  The second step leaves no more bits than
    it was given. *)
Lemma needs_bind {A B : Type} (more : list bool)
    (r r' : result (A * list bool))
    (f f' : A * list bool -> result (B * list bool)) :
  kept more r r' -> needs more r r' ->
  (forall x rest, r = Ok (x, rest) ->
     needs more (f (x, rest)) (f' (x, rest ++ more))) ->
  (forall x rest y rest2, f' (x, rest) = Ok (y, rest2) ->
     length rest2 <= length rest) ->
  needs more (bind r f) (bind r' f').
Proof.
  intros K N Hf Hs. destruct r as [[x rest]| |]; cbn [kept] in K.
  - subst r'. cbn [bind]. now apply Hf.
  - intros _ y rest2 H.
    destruct r' as [[x1 rest1]| |]; cbn [bind] in H; try discriminate.
    specialize (N eq_refl _ _ eq_refl). apply Hs in H. lia.
  - intro H. discriminate.
Qed.

(** Open the steps of a reading that is known to have read something. *)
Ltac open_steps H :=
  repeat first
    [ match type of H with
      | bind ?r _ = Ok _ =>
          let E := fresh "E" in
          destruct r as [[? ?]| |] eqn:E; cbn [bind] in H;
          cbv beta iota zeta in H; [|discriminate H|discriminate H]
      end
    | match type of H with
      | (if ?c then _ else _) = Ok _ => destruct c; [|try discriminate H]
      end ].

Lemma read_symbol_le (table : list (nat * option (list bool)))
    (bits : list bool) (s : nat) (rest : list bool) :
  read_symbol table bits = Ok (s, rest) -> length rest <= length bits.
Proof.
  unfold read_symbol.
  destruct (find (code_starts bits) table) as [[s' [c|]]|];
    [| discriminate | destruct (existsb _ _); discriminate].
  intro H. inversion H; subst. rewrite length_skipn. lia.
Qed.

Ltac leaves_less H :=
  inversion H; subst; clear H;
  repeat match goal with
    | E : read_number _ _ = Ok _ |- _ => apply read_number_shorter in E
    | E : read_symbol _ _ = Ok _ |- _ => apply read_symbol_le in E
    | E : read_table _ _ _ = Ok _ |- _ => apply read_table_shorter in E
    end;
  lia.

(** ** Numbers *)

Lemma read_number_needs (width : nat) (bits more : list bool) :
  needs more (read_number width bits) (read_number width (bits ++ more)).
Proof.
  unfold needs, read_number.
  destruct (length bits <? width) eqn:E; [|discriminate].
  intros _ x rest H. apply Nat.ltb_lt in E.
  destruct (length (bits ++ more) <? width) eqn:E'; [discriminate|].
  apply Nat.ltb_ge in E'. rewrite length_app in E'.
  inversion H; subst. rewrite length_skipn, length_app. lia.
Qed.

(** ** Symbols *)

Lemma starts_with_fits (c bits : list bool) :
  starts_with c bits = true -> length c <= length bits.
Proof.
  revert bits. induction c as [|p c IH]; intros bits H; cbn [length]; [lia|].
  destruct bits as [|b bits]; cbn [starts_with] in H; [discriminate|].
  apply andb_prop in H. destruct H as [_ H]. apply IH in H. cbn [length]. lia.
Qed.

Lemma starts_with_longer (c bits more : list bool) :
  starts_with c (bits ++ more) = true -> starts_with c bits = false ->
  length bits < length c.
Proof.
  revert bits. induction c as [|p c IH]; intros bits H N;
    [destruct bits; discriminate|].
  destruct bits as [|b bits]; cbn [length]; [lia|].
  cbn [app starts_with] in H, N. apply andb_prop in H. destruct H as [Hp H].
  rewrite Hp in N. cbn [andb] in N. specialize (IH _ H N). lia.
Qed.

(** For any table: no code of it is asked to be a prefix code here. *)
Lemma read_symbol_needs (table : list (nat * option (list bool)))
    (bits more : list bool) :
  needs more (read_symbol table bits) (read_symbol table (bits ++ more)).
Proof.
  unfold needs, read_symbol. intros H x rest H'.
  destruct (find (code_starts bits) table) as [[s [c|]]|] eqn:F;
    try discriminate.
  destruct (find (code_starts (bits ++ more)) table) as [[s' [c'|]]|] eqn:F';
    [| discriminate | destruct (existsb _ _) in H'; discriminate].
  inversion H'; subst.
  apply find_some in F'. destruct F' as [Hin Hs].
  unfold code_starts in Hs. cbn [snd] in Hs.
  pose proof (find_none _ _ F _ Hin) as N.
  unfold code_starts in N. cbn [snd] in N.
  pose proof (starts_with_longer _ _ _ Hs N) as L.
  apply starts_with_fits in Hs. rewrite length_app in Hs.
  rewrite length_skipn, length_app. lia.
Qed.

(** ** Lengths and distances *)

Lemma read_table_needs (table : list (nat * nat * Z * Z)) (symbol : nat)
    (bits more : list bool) :
  needs more (read_table table symbol bits)
    (read_table table symbol (bits ++ more)).
Proof.
  unfold read_table.
  destruct (find (fun row => row_code row =? symbol) table)
    as [[[[code width] first] last]|]; [|intro H; discriminate].
  apply needs_bind; [apply read_number_kept | apply read_number_needs | |].
  - intros extra bits1 _. cbv beta iota zeta.
    destruct (first + Z.of_nat extra <=? last)%Z; intro H; discriminate.
  - intros extra bits1 y rest2 H. cbv beta iota zeta in H.
    destruct (first + Z.of_nat extra <=? last)%Z; inversion H; subst; lia.
Qed.

(** ** Lists *)

Lemma begins_with {A : Type} (a b c d : list A) :
  a ++ b = c ++ d -> length b <= length d -> exists t, a = c ++ t.
Proof.
  intros E L. exists (firstn (length a - length c) d).
  assert (La : length a + length b = length c + length d)
    by (rewrite <- !length_app; now rewrite E).
  apply (f_equal (firstn (length a))) in E.
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r in E.
  transitivity (firstn (length a) (c ++ d)); [exact E|].
  rewrite firstn_app. f_equal. apply firstn_all2. lia.
Qed.

(** ** An item *)

Section Item.
  Variable how : checks.
  Variable r : reading.
  Hypothesis Hfollows : follows how r.
  Hypothesis Hcovers : covers how r.
  Hypothesis Hun : unambiguous r.

  (** The head of a dynamic block.  Read once, it is read the same
      whatever follows the bits it used: Milestone 2. *)
  Lemma read_dynamic_codes_needs (bits more : list bool) :
    needs more (read_dynamic_codes how bits)
      (read_dynamic_codes how (bits ++ more)).
  Proof.
    intros H [litlen dist] rest H'.
    destruct (Nat.lt_ge_cases (length rest) (length more)) as [L|L];
      [exact L | exfalso].
    pose proof (read_dynamic_codes_ok how r _ _ _ _ Hfollows H') as D.
    apply dynamic_codes_frame in D. destruct D as [used [E F]].
    destruct (begins_with _ _ _ _ E L) as [t ->].
    rewrite (read_dynamic_codes_complete how r _ _ _ _ Hcovers (F t)) in H.
    discriminate.
  Qed.

  (** **The item of [Items.v].**  The bits that come after are a whole
      number of bytes: a stored block finds its byte boundary from the
      number of bits left. *)
  Theorem item_needs s bits more :
    good s -> whole more ->
    needs more (item how s bits) (item how s (bits ++ more)).
  Proof.
    destruct s as [p out]. intros G W.
    destruct p as [|last|last todo|last|last litlen dist|]; cbn [item].
    - destruct bits as [|last bits1]; cbn [app].
      + intros _ x rest H. destruct more as [|last more1]; [discriminate|].
        open_steps H. cbn [length].
        destruct n as [|[|[|n]]]; try discriminate; leaves_less H.
      + apply needs_bind;
          [apply read_number_kept | apply read_number_needs | |].
        * intros btype bits2 _. cbv beta iota.
          destruct btype as [|[|[|btype]]]; intro H; discriminate.
        * intros btype bits2 y rest2 H. cbv beta iota in H.
          destruct btype as [|[|[|btype]]]; inversion H; subst; lia.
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
      apply needs_bind;
        [apply read_number_kept | apply read_number_needs | |].
      + intros len bits1 _. cbv beta iota.
        apply needs_bind;
          [apply read_number_kept | apply read_number_needs | |].
        * intros nlen bits2 _. cbv beta iota.
          destruct (nlen =? 2 ^ 16 - 1 - len); intro H; discriminate.
        * intros nlen bits2 y rest2 H. cbv beta iota in H.
          destruct (nlen =? 2 ^ 16 - 1 - len); inversion H; subst; lia.
      + intros len bits1 y rest2 H. cbv beta iota in H.
        open_steps H; leaves_less H.
    - destruct todo as [|todo']; [intro H; discriminate|].
      apply needs_bind;
        [apply read_number_kept | apply read_number_needs | |].
      + intros b bits1 _. intro H. discriminate.
      + intros b bits1 y rest2 H. cbv beta iota in H.
        inversion H; subst; lia.
    - apply needs_bind;
        [apply read_dynamic_codes_kept | apply read_dynamic_codes_needs | |].
      + intros [litlen dist] middle _. intro H. discriminate.
      + intros [litlen dist] middle y rest2 H. cbv beta iota in H.
        inversion H; subst; lia.
    - change (a_table litlen /\ a_table dist) in G.
      destruct G as [[ll [Hl ->]] [dl [Hd ->]]].
      apply needs_bind;
        [now apply read_symbol_kept with (max := 15)
        | apply read_symbol_needs | |].
      + intros s bits1 _. cbv beta iota.
        destruct (s <? 256); [intro H; discriminate|].
        destruct (s =? 256); [intro H; discriminate|].
        apply needs_bind;
          [apply read_table_kept | apply read_table_needs | |].
        * intros len bits2 _. cbv beta iota.
          apply needs_bind;
            [now apply read_symbol_kept with (max := 15)
            | apply read_symbol_needs | |].
          -- intros d bits3 _. cbv beta iota.
             apply needs_bind;
               [apply read_table_kept | apply read_table_needs | |].
             ++ intros distance bits4 _. cbv beta iota.
                destruct (distance <=? Z.of_nat (length out))%Z;
                  intro H; discriminate.
             ++ intros distance bits4 y rest2 H. cbv beta iota in H.
                destruct (distance <=? Z.of_nat (length out))%Z;
                  inversion H; subst; lia.
          -- intros d bits3 y rest2 H. cbv beta iota in H.
             open_steps H; leaves_less H.
        * intros len bits2 y rest2 H. cbv beta iota in H.
          open_steps H; leaves_less H.
      + intros s bits1 y rest2 H. cbv beta iota in H.
        open_steps H; leaves_less H.
    - intro H. discriminate.
  Qed.

  (** ** The item with zlib's timing *)

  (** Where Milestone 2's reader of the code lengths reads them, the
      one with zlib's timing does not say "short". *)
  Lemma read_code_lengths_z_not_short cl total :
    forall fuel done bits x,
      read_code_lengths fuel cl total done bits = Ok x ->
      read_code_lengths_z fuel cl total done bits <> Short.
  Proof.
    induction fuel as [|f IH]; intros done bits x;
      cbn [read_code_lengths_z read_code_lengths];
      (destruct (length done =? total); [intros _ H; discriminate|]);
      [intro H; discriminate|].
    destruct (read_symbol cl bits) as [[s bits1]| |]; cbn [bind];
      [|discriminate|discriminate].
    destruct (s <=? 15).
    { destruct (length done <? total); [apply IH | discriminate]. }
    destruct (s =? 16).
    { destruct (last_one done) as [previous|]; [|discriminate].
      destruct (read_number 2 bits1) as [[extra bits2]| |]; cbn [bind];
        [|discriminate|discriminate].
      destruct (length done + (3 + extra) <=? total);
        [apply IH | discriminate]. }
    destruct (s =? 17).
    { destruct (read_number 3 bits1) as [[extra bits2]| |]; cbn [bind];
        [|discriminate|discriminate].
      destruct (length done + (3 + extra) <=? total);
        [apply IH | discriminate]. }
    destruct (s =? 18); [|discriminate].
    destruct (read_number 7 bits1) as [[extra bits2]| |]; cbn [bind];
      [|discriminate|discriminate].
    destruct (length done + (11 + extra) <=? total);
      [apply IH | discriminate].
  Qed.

  Lemma read_dynamic_codes_z_not_short bits x :
    read_dynamic_codes how bits = Ok x ->
    read_dynamic_codes_z how bits <> Short.
  Proof.
    unfold read_dynamic_codes, read_dynamic_codes_z.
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
    cbv zeta. destruct (fullb 7 (code_length_code given)); [|discriminate].
    destruct (read_code_lengths (S (length bits4))
                (code_table (code_length_code given))
                (hlit + hdist + 258) [] bits4) as [[lens bits5]| |] eqn:E;
      cbn [bind]; [|discriminate|discriminate].
    intros _ H. apply (read_code_lengths_z_not_short _ _ _ _ _ _ E).
    destruct (read_code_lengths_z (S (length bits4))
                (code_table (code_length_code given))
                (hlit + hdist + 258) [] bits4) as [[lens' bits5']| |];
      cbn [bind] in H; [exfalso | reflexivity | discriminate].
    destruct (nth 256 (firstn (hlit + 257) lens') 0 =? 0); [discriminate|].
    destruct (check_literal_code how (firstn (hlit + 257) lens')
              && check_distance_code how (skipn (hlit + 257) lens'));
      discriminate.
  Qed.

  (** Where the item of [Items.v] is read, the item with zlib's timing
      does not say "short". *)
  Lemma item_z_not_short s bits x :
    item how s bits = Ok x -> item_z how s bits <> Short.
  Proof.
    destruct s as [p out].
    destruct p as [|last|last todo|last|last litlen dist|];
      try (cbn [item_z]; intros H N; rewrite H in N; discriminate).
    - cbn [item_z item].
      destruct (read_dynamic_codes how bits) as [[codes middle]| |] eqn:E;
        cbn [bind]; [|discriminate|discriminate].
      intros _ H. apply (read_dynamic_codes_z_not_short _ _ E).
      destruct (read_dynamic_codes_z how bits) as [[codes' middle']| |];
        cbn [bind] in H; [discriminate | reflexivity | discriminate].
    - intros H N.
      rewrite (item_ok_z how (Symbols last litlen dist, out) bits x
                 ltac:(intros l; cbn [fst]; discriminate) H) in N.
      discriminate.
  Qed.

  (** **The item with zlib's timing.** *)
  Theorem item_z_needs s bits more :
    good s -> whole more ->
    needs more (item_z how s bits) (item_z how s (bits ++ more)).
  Proof.
    intros G W H s' rest H'. apply item_z_ok in H'.
    pose proof (item_kept how s bits more G W) as K.
    destruct (item how s bits) as [[s1 rest1]| |] eqn:E; cbn [kept] in K.
    - exfalso. exact (item_z_not_short _ _ _ E H).
    - exact (item_needs s bits more G W E _ _ H').
    - rewrite K in H'. discriminate.
  Qed.

  (** ** Taking back the bits that were not used

      What [Resume.v] has the other way round: an item read from bits
      with more after them, which leaves all of those, is read from the
      bits alone. *)
  Theorem item_without s bits more s' rest :
    good s -> whole more ->
    item how s (bits ++ more) = Ok (s', rest ++ more) ->
    item how s bits = Ok (s', rest).
  Proof.
    intros G W H.
    pose proof (item_kept how s bits more G W) as K.
    destruct (item how s bits) as [[s1 rest1]| |] eqn:E; cbn [kept] in K.
    - rewrite K in H. inversion H; subst.
      apply app_inv_tail in H2. now subst.
    - pose proof (item_needs s bits more G W E _ _ H) as L.
      rewrite length_app in L. lia.
    - rewrite K in H. discriminate.
  Qed.
End Item.
