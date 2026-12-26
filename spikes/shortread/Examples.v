(** * The decoder run on a few streams, and a caller that is wrong

    [feed] makes the calls: one call of [Resume.call] for each piece, for
    as long as the decoder stops for want of bits.  [feed_fed] says that
    what it computes is what the relation [fed] of [Resume.v] says, so
    the examples below are about the relation the theorems are about.

    The examples are computed by Rocq's kernel.  They are a few, to show
    the thing run.  The trial against zlib, [trial.py], runs many. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateZlib DeflateZlibFacts DeflateDecodeComplete.
Require Import Resume Items.
Import ListNotations.
Local Open Scope Z_scope.

(** The calls, as a function.  It answers how the last call stopped, the
    data so far, and the number of bits not used: those the decoder
    holds, and those of the pieces that were never given. *)
Fixpoint feed (how : checks) (s : state) (held : list bool)
    (pieces : list (list Z)) : option (stop * list Z * nat) :=
  match pieces with
  | [] => None
  | p :: ps =>
      match call ended (item how) s held (bits_of_bytes p) with
      | None => None
      | Some (Wants, s', rest) =>
          match ps with
          | [] => Some (Wants, snd s', length rest)
          | _ => feed how s' rest ps
          end
      | Some (stop', s', rest) =>
          Some (stop', snd s',
                (length rest + 8 * length (concat ps))%nat)
      end
  end.

Section Feed.
  Variable how : checks.
  Variable r : reading.
  Hypothesis Hfollows : follows how r.
  Hypothesis Hun : unambiguous r.

  Lemma call_is_run s held piece stop' s' rest :
    good s ->
    call ended (item how) s held piece = Some (stop', s', rest) ->
    Resume.run ended (item how) s (held ++ piece) stop' s' rest.
  Proof.
    intros G E.
    destruct (call_run good ended (item how)
                (item_good how r Hfollows Hun) (item_shorter how r Hfollows)
                s held piece G) as [h [s1 [r1 [E1 R]]]].
    rewrite E in E1. inversion E1; subst. exact R.
  Qed.

  (** What [feed] computes is what [fed] says. *)
  Theorem feed_fed : forall pieces s held stop' data n,
    good s ->
    feed how s held pieces = Some (stop', data, n) ->
    exists s' rest,
      fed how s held (map bits_of_bytes pieces) stop' s' rest /\
      snd s' = data /\ length rest = n.
  Proof.
    induction pieces as [|p ps IH]; intros s held stop' data n G H;
      [discriminate|].
    cbn [feed] in H.
    destruct (call ended (item how) s held (bits_of_bytes p))
      as [[[h s1] rest1]|] eqn:E; [|discriminate].
    pose proof (call_is_run _ _ _ _ _ _ G E) as R.
    assert (Stops : h <> Wants ->
              Some (h, snd s1, (length rest1 + 8 * length (concat ps))%nat)
              = Some (stop', data, n) ->
              exists s' rest,
                fed how s held (map bits_of_bytes (p :: ps)) stop' s' rest /\
                snd s' = data /\ length rest = n).
    { intros NW H'. inversion H'; subst. cbn [map].
      destruct ps as [|p2 ps].
      - exists s1, rest1. split; [now apply fed_last|].
        split; [reflexivity|]. cbn. lia.
      - exists s1, (rest1 ++ concat (map bits_of_bytes (p2 :: ps))).
        split; [apply fed_stops; [discriminate | exact NW | exact R]|].
        split; [reflexivity|].
        rewrite length_app, <- bits_of_bytes_concat, bits_of_bytes_length.
        reflexivity. }
    destruct h; [apply Stops; [discriminate | exact H] | |
                 apply Stops; [discriminate | exact H]].
    destruct ps as [|p2 ps].
    - inversion H; subst. exists s1, rest1. cbn [map].
      split; [now apply fed_last|]. now split.
    - assert (G1 : good s1).
      { destruct R as [Rd _].
        exact (reads_good good ended (item how)
                 (item_good how r Hfollows Hun) _ _ _ _ G Rd). }
      destruct (IH s1 rest1 stop' data n G1 H) as [s' [rest [F [Hd Hn]]]].
      exists s', rest. split; [|now split].
      cbn [map]. eapply fed_wants; [discriminate | exact R | exact F].
  Qed.
End Feed.

Definition start : state := (Block, []).

Definition zlib_feed := feed zlib_checks start [].

(** ** A compressed block

    The four bytes [73 c4 06 00] are one block with the fixed codes: the
    letter A, then a copy of twenty more from one byte back. *)
Definition As : list Z := [115; 196; 6; 0].
Definition twenty_one : list Z := repeat 65 21.

Example As_at_once : zlib_feed [As] = Some (Done, twenty_one, 0%nat).
Proof. vm_compute. reflexivity. Qed.

(** After the first byte alone the decoder waits.  It has read the three
    bits that start the block, and holds the other five: they are the
    start of a symbol whose code is eight bits long. *)
Example As_first_byte : zlib_feed [[115]] = Some (Wants, [], 5%nat).
Proof. vm_compute. reflexivity. Qed.

(** Cut after each byte in turn, and a byte at a time: the same end. *)
Example As_1_3 : zlib_feed [[115]; [196; 6; 0]] = zlib_feed [As].
Proof. vm_compute. reflexivity. Qed.
Example As_2_2 : zlib_feed [[115; 196]; [6; 0]] = zlib_feed [As].
Proof. vm_compute. reflexivity. Qed.
Example As_3_1 : zlib_feed [[115; 196; 6]; [0]] = zlib_feed [As].
Proof. vm_compute. reflexivity. Qed.
Example As_each : zlib_feed [[115]; [196]; [6]; [0]] = zlib_feed [As].
Proof. vm_compute. reflexivity. Qed.

(** After two bytes the letter is out, and the decoder waits before the
    copy.  It holds five bits, the start of the length's symbol. *)
Example As_two_bytes : zlib_feed [[115; 196]] = Some (Wants, [65], 5%nat).
Proof. vm_compute. reflexivity. Qed.

(** After three bytes it waits inside the copy.  The length has been
    given whole, in nine bits, and four of the distance's five.  All
    thirteen are held, where zlib holds the four: a length with its
    distance is one item here, read again from its start. *)
Example As_three_bytes :
  zlib_feed [[115; 196; 6]] = Some (Wants, [65], 13%nat).
Proof. vm_compute. reflexivity. Qed.

(** Bytes after the stream are not used. *)
Example As_and_more :
  zlib_feed [[115; 196]; [6; 0; 9]; [9; 9]] = Some (Done, twenty_one, 24%nat).
Proof. vm_compute. reflexivity. Qed.

(** ** A stored block

    [01 03 00 fc ff 61 62 63]: the last block, stored, three bytes. *)
Definition abc : list Z := [1; 3; 0; 252; 255; 97; 98; 99].

Example abc_at_once : zlib_feed [abc] = Some (Done, [97; 98; 99], 0%nat).
Proof. vm_compute. reflexivity. Qed.

(** Cut inside the length, and inside the data. *)
Example abc_cut :
  zlib_feed [[1; 3]; [0; 252; 255; 97]; [98; 99]] = zlib_feed [abc].
Proof. vm_compute. reflexivity. Qed.

(** After the header byte and one byte of the length, the decoder holds
    the bits it cannot use yet: five of the header byte, and eight. *)
Example abc_in_length : zlib_feed [[1; 3]] = Some (Wants, [], 13%nat).
Proof. vm_compute. reflexivity. Qed.

(** Data is given out a byte at a time, as it comes. *)
Example abc_in_data :
  zlib_feed [[1; 3; 0; 252; 255; 97]] = Some (Wants, [97], 0%nat).
Proof. vm_compute. reflexivity. Qed.

(** ** Input that is no stream *)

(** A length and a complement that do not agree: refused, in the call
    that gives the last of the four bytes.  The bits of an item that is
    refused count as not used: the five left of the header byte, and the
    thirty-two. *)
Example bad_complement :
  zlib_feed [[1; 0]; [0; 0]; [0]] = Some (Refused, [], 37%nat).
Proof. vm_compute. reflexivity. Qed.

(** The call before it waits. *)
Example bad_complement_before :
  zlib_feed [[1; 0]; [0; 0]] = Some (Wants, [], 29%nat).
Proof. vm_compute. reflexivity. Qed.

(** A stream cut short: the decoder waits, however it was given. *)
Example cut_short :
  zlib_feed [[115]; [196]; [6]] = zlib_feed [[115; 196; 6]].
Proof. vm_compute. reflexivity. Qed.

(** ** A caller that is wrong on purpose

    [feed_dropping] is [feed], but it gives the decoder none of the bits
    it held when it stopped.  That is a caller of a decoder that does not
    keep them. *)
Fixpoint feed_dropping (how : checks) (s : state)
    (pieces : list (list Z)) : option (stop * list Z * nat) :=
  match pieces with
  | [] => None
  | p :: ps =>
      match call ended (item how) s [] (bits_of_bytes p) with
      | None => None
      | Some (Wants, s', rest) =>
          match ps with
          | [] => Some (Wants, snd s', length rest)
          | _ => feed_dropping how s' ps
          end
      | Some (stop', s', rest) =>
          Some (stop', snd s',
                (length rest + 8 * length (concat ps))%nat)
      end
  end.

(** Given the stream whole it does no harm. *)
Example dropping_at_once :
  feed_dropping zlib_checks start [As] = zlib_feed [As].
Proof. vm_compute. reflexivity. Qed.

(** Cut after the first byte, it does not end as the stream does. *)
Theorem dropping_differs :
  feed_dropping zlib_checks start [[115]; [196; 6; 0]] <> zlib_feed [As].
Proof. vm_compute. discriminate. Qed.

(** Nor does a stored block cut inside its length. *)
Theorem dropping_differs_stored :
  feed_dropping zlib_checks start [[1; 3]; [0; 252; 255; 97; 98; 99]]
  <> zlib_feed [abc].
Proof. vm_compute. discriminate. Qed.
