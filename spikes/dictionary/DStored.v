(** * A dictionary as a stored block

    The bytes of a stored block that is not the
    last, holding [d].  The decoder of [Items.v] reads them from the
    start of a block to the start of the next, with [d] after the data
    so far.  So a stream read with a dictionary before it stands, to
    the function, as a stream with no dictionary that starts with this
    block. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete DeflateCodeFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call CallEnd
  CallTook CallRefuse.
Import ListNotations.

Definition stored (d : list Z) : list Z :=
  let n := length d in
  [0%Z; Z.of_nat (n mod 256); Z.of_nat (n / 256);
   Z.of_nat (255 - n mod 256); Z.of_nat (255 - n / 256)] ++ d.

(** A dictionary of any length, as stored blocks of at most 255 bytes
    each, none the last. *)
Fixpoint blocks_of (fuel : nat) (d : list Z) : list Z :=
  match fuel with
  | 0 => []
  | S f =>
      match d with
      | [] => []
      | _ => stored (firstn 255 d) ++ blocks_of f (skipn 255 d)
      end
  end.

Definition as_blocks (d : list Z) : list Z := blocks_of (length d) d.

Lemma bytes_split (n : nat) (d : list Z) :
  all_bytes d -> all_bytes (firstn n d) /\ all_bytes (skipn n d).
Proof.
  intro AB. rewrite <- (firstn_skipn n d) in AB.
  now apply Forall_app in AB.
Qed.

Lemma two_bytes (a b : nat) (rest : list bool) :
  a < 256 -> b < 256 ->
  read_number 16 (bits_of_bytes [Z.of_nat a; Z.of_nat b] ++ rest)
  = Ok (a + 256 * b, rest).
Proof.
  intros A B. unfold read_number, bits_of_bytes. cbn [flat_map].
  unfold bits_of_byte. rewrite !Nat2Z.id, app_nil_r.
  pose proof (number_bits_length 8 a) as La.
  pose proof (number_bits_length 8 b) as Lb.
  assert (L : length (number_bits 8 a ++ number_bits 8 b) = 16)
    by (rewrite length_app; lia).
  destruct (length ((number_bits 8 a ++ number_bits 8 b) ++ rest) <? 16) eqn:E.
  { apply Nat.ltb_lt in E. rewrite length_app in E. lia. }
  rewrite firstn_exact, skipn_exact by (symmetry; exact L).
  rewrite value_of_app, La, !value_of_number_bits
    by (change (2 ^ 8) with 256; assumption).
  reflexivity.
Qed.

Lemma one_byte (b : Z) (rest : list bool) :
  is_byte b ->
  read_number 8 (bits_of_byte b ++ rest) = Ok (Z.to_nat b, rest).
Proof.
  intros [B0 B1]. unfold bits_of_byte.
  apply read_number_complete. change (2 ^ 8) with 256. lia.
Qed.

Section Reads.
  Variable how : checks.
  Let reads := Resume.reads ended (item how).

  Lemma reads_data rest : forall d out,
    all_bytes d ->
    reads (data_next false (length d), out) (bits_of_bytes d ++ rest)
          (Block, out ++ d) rest.
  Proof.
    induction d as [|b d IH]; intros out AB.
    - cbn. rewrite app_nil_r. constructor.
    - inversion AB as [|? ? Bb AB']; subst.
      cbn [length data_next].
      eapply reads_one with (s1 := (data_next false (length d), out ++ [b]))
                            (bits1 := bits_of_bytes d ++ rest).
      + reflexivity.
      + cbn [item]. change (bits_of_bytes (b :: d)) with
          (bits_of_byte b ++ bits_of_bytes d).
        rewrite <- app_assoc, (one_byte b _ Bb). cbn [bind].
        rewrite Z2Nat.id by (destruct Bb; lia). reflexivity.
      + replace (out ++ b :: d) with ((out ++ [b]) ++ d)
          by (rewrite <- app_assoc; reflexivity).
        exact (IH _ AB').
  Qed.

  (** A stored block of [d], not the last, read from the start of a
      block. *)
  Theorem reads_stored d out rest :
    all_bytes d -> length d < 256 * 256 -> whole rest ->
    reads (Block, out) (bits_of_bytes (stored d) ++ rest)
          (Block, out ++ d) rest.
  Proof.
    intros AB Len Wr.
    remember (length d) as n eqn:Hn.
    assert (M : n mod 256 < 256) by (apply Nat.mod_upper_bound; lia).
    assert (Q : n / 256 < 256) by (apply Nat.Div0.div_lt_upper_bound; exact Len).
    pose proof (Nat.div_mod_eq n 256) as DM.
    set (lens := [Z.of_nat (n mod 256); Z.of_nat (n / 256)]).
    set (nlens := [Z.of_nat (255 - n mod 256); Z.of_nat (255 - n / 256)]).
    assert (E : stored d = [0%Z] ++ lens ++ nlens ++ d)
      by (unfold stored; rewrite <- Hn; reflexivity).
    rewrite E, !bits_of_bytes_app, <- !app_assoc. clear E.
    change (bits_of_bytes [0%Z]) with (repeat false 8).
    set (tail := bits_of_bytes lens ++ bits_of_bytes nlens
                 ++ bits_of_bytes d ++ rest).
    (* the three bits that start the block *)
    eapply reads_one with (s1 := (Lengths false, out))
                          (bits1 := repeat false 5 ++ tail).
    { reflexivity. }
    { cbn. reflexivity. }
    (* the two lengths *)
    eapply reads_one with (s1 := (data_next false n, out))
                          (bits1 := bits_of_bytes d ++ rest).
    { reflexivity. }
    { cbn [item].
      assert (Al : skipn (length (repeat false 5 ++ tail) mod 8)
                     (repeat false 5 ++ tail) = tail).
      { assert (W : whole tail).
        { unfold tail.
          apply whole_app; [apply whole_bytes|].
          apply whole_app; [apply whole_bytes|].
          apply whole_app; [apply whole_bytes | exact Wr]. }
        unfold whole in W.
        rewrite length_app. cbn [repeat length].
        rewrite Nat.Div0.add_mod, W. cbn. reflexivity. }
      rewrite Al. unfold tail.
      unfold lens. rewrite (two_bytes _ _ _ M Q). cbn [bind].
      unfold nlens.
      rewrite (two_bytes (255 - n mod 256) (255 - n / 256))
        by lia.
      cbn [bind].
      replace (255 - n mod 256 + 256 * (255 - n / 256)
               =? 2 ^ 16 - 1 - (n mod 256 + 256 * (n / 256)))
        with true.
      2:{ symmetry. apply Nat.eqb_eq. change (2 ^ 16) with (256 * 256). lia. }
      replace (n mod 256 + 256 * (n / 256)) with n by lia.
      reflexivity. }
    rewrite Hn. exact (reads_data rest d out AB).
  Qed.

  Lemma reads_then a ba b bb c bc :
    reads a ba b bb -> reads b bb c bc -> reads a ba c bc.
  Proof.
    induction 1 as [|s bits s1 bits1 s2 bits2 E I _ IH]; intro R;
      [exact R|].
    eapply reads_one; [exact E | exact I | exact (IH R)].
  Qed.

  (** The blocks of [d], read from the start of a block. *)
  Theorem reads_blocks rest : forall fuel d out,
    all_bytes d -> length d <= fuel -> whole rest ->
    reads (Block, out) (bits_of_bytes (blocks_of fuel d) ++ rest)
          (Block, out ++ d) rest.
  Proof.
    induction fuel as [|f IH]; intros d out AB Len Wr.
    - destruct d; [|cbn in Len; lia]. cbn. rewrite app_nil_r. constructor.
    - destruct d as [|x d'].
      { cbn. rewrite app_nil_r. constructor. }
      cbn [blocks_of]. set (dd := x :: d') in *.
      destruct (bytes_split 255 dd AB) as [Ah At].
      rewrite bits_of_bytes_app, <- app_assoc.
      eapply reads_then.
      + apply (reads_stored (firstn 255 dd) out); [exact Ah | |].
        * pose proof (firstn_le_length 255 dd). lia.
        * apply whole_app; [apply whole_bytes | exact Wr].
      + replace (out ++ dd) with ((out ++ firstn 255 dd) ++ skipn 255 dd)
          by (now rewrite <- app_assoc, firstn_skipn).
        apply IH; [exact At | | exact Wr].
        rewrite length_skipn. unfold dd in *. cbn [length] in *. lia.
  Qed.
End Reads.

(** ** The function's own account of the bytes taken *)

(** The function for the data, as [Room.v] keeps it, with [d] written
    and nothing else: where a stored block of [d] leaves it. *)
Definition with_data (d : list Z) : shaped (K := kept_state) :=
  ((Block, d, [], false), [], false).

Theorem took_blocks d :
  all_bytes d -> took2 zlib_checks (with_data d) (as_blocks d).
Proof.
  intros AB. unfold took2, took, with_data. split.
  - split; [reflexivity|]. split; [exact I|]. intros _. split.
    + pose proof (reads_blocks zlib_checks [] (length d) d [] AB
                    (Nat.le_refl _) eq_refl) as R. fold (as_blocks d) in R.
      rewrite app_nil_r in R. cbn [app] in R.
      unfold place_of, all_data, written, pending. cbn [fst snd].
      rewrite app_nil_r. exact R.
    + left. cbn. lia.
  - intro X. discriminate X.
Qed.

(** ** Runs, computed

    The function for the data, at the start of a raw stream, given the
    blocks of a dictionary and room for it: it stops for more input,
    with all of them used, and what it keeps is the start with the
    dictionary put before the data, as [inflateSetDictionary] leaves
    it ([seed] of [DWhole.v]). *)
Require Import Whole DWhole.

Definition after_blocks (d : list Z) (room : nat) :=
  call_fast zlib_checks as_zlib true shaped_start_f (as_blocks d) room.
Definition abc : list Z := [97; 98; 99]%Z.
Definition three_hundred : list Z :=
  map (fun i => Z.of_nat (i mod 251)) (seq 0 300).

Example abc_blocks : as_blocks abc = [0; 3; 0; 252; 255; 97; 98; 99]%Z.
Proof. reflexivity. Qed.

Example abc_read :
  after_blocks abc 3 = Some (RWants, seed shaped_start_f abc, 8, 0).
Proof. vm_compute. reflexivity. Qed.

Example nothing_read :
  after_blocks [] 0 = Some (RWants, seed shaped_start_f [], 0, 0).
Proof. vm_compute. reflexivity. Qed.

(** Three hundred bytes are two blocks, of 255 and of 45. *)
Example three_hundred_read :
  after_blocks three_hundred 300
  = Some (RWants, seed shaped_start_f three_hundred, 310, 0).
Proof. vm_compute. reflexivity. Qed.

(** With a byte of room too few the call stops for room, a byte of the
    block unread. *)
Example abc_a_byte_short :
  exists c, after_blocks abc 2 = Some (RFull, c, 7, 0).
Proof. vm_compute. eexists. reflexivity. Qed.
