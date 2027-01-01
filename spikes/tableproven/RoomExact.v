(** The room, said by the table that is built.

    [room_for] is said over the states of the model's loop.  For a call
    that builds a table it comes to one thing: the table built is no
    longer than the room.  So a caller that knows how long the model's
    table is knows what room to give, and a caller that gives less has
    not met the contract.

    And a caller that puts the table of literal and length codes at the
    start of 1,444 entries has room after it for a table of distance
    codes, as [inflate] does for a dynamic block.

    Of the model only.  The proofs are the collaborator's, from the
    review of 2027-01-01. *)
From Stdlib Require Import List Bool ZArith Lia.
Require Import Table Single Filled Safe RoomFor.
Require General Returned Accepts.
Import ListNotations.
Open Scope Z_scope.

(** A table the loop returns from a safe state, under the room, is
    within the room. *)
Lemma finish_fits ty lens bits N t r :
  room_for ty lens bits N ->
  inflate_table ty lens bits = Built t r ->
  forall fuel s,
  safe ty lens (root_of lens bits) (max_of lens) fuel s ->
  too_much ty (used s) = false ->
  make fuel ty lens (sorted lens) (root_of lens bits) (max_of lens) s = Built t r ->
  Z.of_nat (length t) <= N.
Proof.
  intros Room Result. induction fuel as [|fuel IH]; intros s S0 T M; [discriminate|].
  assert (Bound : used s <= N) by (eapply Room; [exact S0|now rewrite Result|exact T]).
  rewrite safe_unfold in S0. destruct S0 as [[Size _] Next].
  rewrite General.make_unfold in M. cbv zeta in Next, M.
  destruct ((nth (len s) (count s) 0 - 1) =? 0)%nat.
  1: destruct (len s =? max_of lens)%nat.
  1: { injection M as <- <-. destruct (back_increment (len s) (huff s) =? 0);
        rewrite ?set_at_length, fill_length, Size; exact Bound. }
  1: destruct Next as [_ [_ Next]].
  all: unfold safe_to in Next; unfold General.go_to in M;
    match type of M with
    | (if ?b then _ else _) = _ => destruct b
    end; cbv zeta in Next, M;
    [destruct Next as [_ [_ Next]];
     match type of M with
     | (if ?b then _ else _) = _ => destruct b eqn:Test
     end; [discriminate|destruct Next as [_ Next]] | ];
    (eapply IH; [exact Next|cbn [used]; assumption|exact M]).
Qed.

(** **For a table that is built, the room is that the table fits.** *)
Theorem room_exact_on_success ty lens bits t r N :
  Forall (fun l => (l <= 15)%nat) lens ->
  (length lens <= syms ty)%nat ->
  2 <= N ->
  inflate_table ty lens bits = Built t r ->
  (room_for ty lens bits N <-> Z.of_nat (length t) <= N).
Proof.
  intros F L Low R. split.
  - intro Room.
    destruct (Forall_dec (fun l => l = 0%nat) (fun l => Nat.eq_dec l 0) lens)
      as [Zero|SomeCode].
    + rewrite (Accepts.no_codes_table ty lens bits Zero) in R.
      injection R as <- <-. exact Low.
    + assert (NI : inflate_table ty lens bits <> Invalid) by congruence.
      pose proof (every_run_safe ty lens bits F L NI SomeCode) as S0.
      pose proof R as A. rewrite inflate_table_runs in A.
      destruct (max_of lens =? 0)%nat.
      { injection A as <- <-. exact Low. }
      destruct (left_from (counts lens) 1 MAXBITS 1); [|discriminate].
      match type of A with (if ?c then _ else _) = _ => destruct c end;
        [discriminate|].
      match type of A with (if ?c then _ else _) = _ => destruct c eqn:E end;
        [discriminate|].
      eapply (finish_fits _ _ _ _ _ _ Room R); [exact S0 | exact E | exact A].
  - intros H f s Safe Makes _. rewrite R in Makes.
    pose proof (make_grows _ _ _ _ _ _ _ _ _ Makes).
    cbn [safe] in Safe. destruct Safe as [[Size _] _]. lia.
Qed.

(** **After the table of literal and length codes there is room for the
    table of distance codes,** in 1,444 entries, with the roots of 9
    and 6 that [inflate] asks for. *)
Theorem enough_after_lens ll dl lt lr :
  inflate_table LENS ll 9 = Built lt lr ->
  let n := 1444 - Z.of_nat (length lt) in
  2 <= n <= 65536 /\ room_for DISTS dl 6 n.
Proof.
  intro H. apply Returned.built_fits in H.
  unfold too_much, ENOUGH_LENS in H. apply Z.ltb_ge in H.
  cbv zeta. split; [lia|apply room_dists; lia].
Qed.
