(** Every answer the model of inflate_table gives, for any list of
    lengths of at most 15 bits, and what the list then is. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts DeflateDecodeComplete.
Require Import Table Lemmas Accepts Single InOrder Walk Filled Tile Agrees Decodes
  Order Multi General Final One.
Import ListNotations.
Open Scope nat_scope.

Lemma one_takes : forall lens i,
  weight 15 (nth i lens 0) <= list_sum (map (weight 15) lens).
Proof.
  induction lens as [|a r IH]; intro i.
  - destruct i; cbn; lia.
  - cbn [map]. rewrite list_sum_cons. destruct i as [|i]; cbn [nth]; [lia|].
    pose proof (IH i). lia.
Qed.

Lemma two_take : forall lens i j, i <> j ->
  weight 15 (nth i lens 0) + weight 15 (nth j lens 0)
  <= list_sum (map (weight 15) lens).
Proof.
  induction lens as [|a r IH]; intros i j N.
  - destruct i, j; cbn; lia.
  - cbn [map]. rewrite list_sum_cons.
    destruct i as [|i], j as [|j]; cbn [nth]; [congruence| | |].
    + pose proof (one_takes r j). lia.
    + pose proof (one_takes r i). lia.
    + pose proof (IH i j ltac:(congruence)). lia.
Qed.

(** The code of the code lengths is never short of room. *)
Lemma make_codes_room : forall fuel lens work root max s,
  make fuel CODES lens work root max s <> Not_enough.
Proof.
  induction fuel as [|f IH]; intros lens work root max s; [discriminate|].
  cbn [make]. cbv zeta. cbn [too_much].
  repeat match goal with
         | |- context [if ?c then _ else _] => destruct c
         end; try discriminate; apply IH.
Qed.

Lemma codes_never_short_of_room lens bits :
  inflate_table CODES lens bits <> Not_enough.
Proof.
  unfold inflate_table. cbv zeta. cbn [too_much].
  destruct (max_from (counts lens) MAXBITS =? 0); [discriminate|].
  destruct (left_from (counts lens) 1 MAXBITS 1) as [z|]; [|discriminate].
  destruct ((0 <? z)%Z && (true || negb (max_from (counts lens) MAXBITS =? 1)));
    [discriminate|].
  apply make_codes_room.
Qed.

Lemma half : 2 ^ 15 = 2 ^ 14 + 2 ^ 14.
Proof. reflexivity. Qed.

(** A list that takes less than the whole space, with no code of two
    bits or more and some code, is one symbol of one bit. *)
Lemma short_is_single lens :
  space_used 15 lens < 2 ^ 15 ->
  Forall (fun l => ~ 2 <= l) lens ->
  ~ Forall (fun l => l = 0) lens ->
  single_code lens.
Proof.
  intros Sp Small Some1. rewrite space_used_weight in Sp.
  apply (neg_Forall_Exists_neg (fun l => Nat.eq_dec l 0)) in Some1.
  apply Exists_exists in Some1. destruct Some1 as (x & Ix & Nx).
  rewrite Forall_forall in Small. pose proof (Small x Ix) as Sx.
  assert (x = 1) by lia. subst x.
  destruct (In_nth lens 1 0 Ix) as (n & _ & En).
  exists n. split; [exact En|]. intros m Nm.
  destruct (Nat.lt_ge_cases m (length lens)) as [Hm|Hm];
    [|now apply nth_overflow].
  pose proof (Small _ (nth_In lens 0 Hm)) as Sm.
  destruct (Nat.eq_dec (nth m lens 0) 0) as [Z0|Nz]; [exact Z0|exfalso].
  assert (E1 : nth m lens 0 = 1) by lia.
  pose proof (two_take lens n m ltac:(congruence)) as T.
  rewrite En, E1 in T. change (weight 15 1) with (2 ^ 14) in T.
  rewrite half in Sp. lia.
Qed.

(** **Every answer of the model.**  It does not run out.  It refuses a
    list exactly as it should; it says "not enough room" only of a
    complete code, and never of the code of the code lengths; and a
    table it builds is one of three: a complete code's, in which a
    lookup finds the very entry zlib makes for the symbol the
    specification reads; one symbol of one
    bit; or no symbol at all. *)
Theorem model_answers ty lens bits :
  Forall (fun l => l <= 15) lens ->
  match inflate_table ty lens bits with
  | Stuck => False
  | Invalid =>
      ~ full 15 lens /\ ~ Forall (fun l => l = 0) lens
      /\ (ty = CODES \/ ~ single_code lens)
  | Not_enough => full 15 lens /\ ty <> CODES
  | Built t root =>
      (full 15 lens /\ forall b, agrees_exactly ty lens root t b)
      \/ (single_code lens /\ ty <> CODES /\ root = 1
          /\ exists n, nth n lens 0 = 1
                       /\ t = [Some (entry_for ty n 1%Z); Some (64, 1, 0)%Z])
      \/ (Forall (fun l => l = 0) lens /\ root = 1
          /\ t = [Some (64, 1, 0)%Z; Some (64, 1, 0)%Z])
  end.
Proof.
  intro F.
  destruct (Forall_dec (fun l => l = 0) (fun l => Nat.eq_dec l 0) lens)
    as [Z0|NZ].
  { rewrite (no_codes_table ty lens bits Z0). right. right. now repeat split. }
  assert (NoSingle : forall n, nth n lens 0 = 1 ->
            (forall m, m <> n -> nth m lens 0 = 0) ->
            space_used 15 lens = 2 ^ 14).
  { intros n One Rest. exact (space_one lens n One Rest). }
  destruct (Nat.lt_trichotomy (space_used 15 lens) (2 ^ 15)) as [Lt|[Eq|Gt]].
  - (* less than the whole space *)
    assert (NF : ~ full 15 lens) by (intros [_ E]; lia).
    destruct (Exists_dec (fun l => 2 <= l) lens (fun l => le_dec 2 l))
      as [Ex|NEx].
    + apply Exists_exists in Ex. destruct Ex as (l & Il & Hl).
      rewrite (too_few_refused ty lens bits l F Lt Il Hl).
      split; [exact NF|]. split; [exact NZ|]. right.
      intros (n & One & Rest). destruct (In_nth lens l 0 Il) as (i & _ & Ei).
      destruct (Nat.eq_dec i n) as [->|N]; [rewrite One in Ei|rewrite (Rest i N) in Ei]; lia.
    + apply Forall_Exists_neg in NEx.
      pose proof (short_is_single lens Lt NEx NZ) as S1.
      assert (D : {ty = CODES} + {ty <> CODES})
        by (destruct ty; [now left|right; discriminate|right; discriminate]).
      destruct D as [->|Ty].
      * destruct S1 as (n & One & Rest).
        assert (I1 : In 1 lens).
        { rewrite <- One. apply nth_In. exact (n_in lens n One). }
        rewrite (too_few_codes_refused lens bits 1 F Lt I1 (le_n 1)).
        split; [exact NF|]. split; [exact NZ|]. now left.
      * pose proof S1 as (n & One & Rest).
        rewrite (single_code_table lens n One Rest ty bits Ty).
        right. left. split; [exact S1|]. split; [exact Ty|]. split; [reflexivity|].
        exists n. now split.
  - (* the whole space *)
    assert (Fu : full 15 lens) by (split; assumption).
    pose proof (inflate_table_decodes_exactly ty lens bits Fu) as K.
    destruct (inflate_table ty lens bits) as [t r| | |] eqn:E;
      [left; now split|contradiction| |exact K].
    split; [exact Fu|]. intros ->.
    exact (codes_never_short_of_room lens bits E).
  - (* more than the whole space *)
    rewrite (too_many_refused ty lens bits F Gt).
    split; [intros [_ E]; lia|]. split; [exact NZ|]. right.
    intros (n & One & Rest). pose proof (NoSingle n One Rest) as E.
    rewrite half in Gt. lia.
Qed.
