(** * The function with room leaves an end of its bits

    [Call.v] asks one thing of the function underneath: the bits it
    leaves are an end of the bits it was given, the bits held with the
    bits of the bytes.  Here that is proven of the function of [Room.v],
    from its start on.  So what [Call.v] proves under that condition
    holds of the function in the decided shape without it:

    - [slow_nothing_lost]: where a call does not refuse, the bits it
      keeps, with the bits of the bytes it left, are the bits the
      function of [Room.v] kept;
    - [slow_goes_on_the_same]: a caller who gives again the bytes a call
      left, with more after them, goes on as the function of [Room.v]
      goes on from the bits it kept.

    Each reader of Milestone 2 that answers [Ok] is already proven to
    leave an end of its bits.  What is new here is the same of an item,
    of a copy from too far back, and of a call with room. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateDecodeComplete DeflateZlib DeflateZlibFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call.
Import ListNotations.

Section Ends.
  Variable how : checks.
  Variable r : reading.
  Hypothesis Hfollows : follows how r.
  Hypothesis Hun : unambiguous r.

  (** An item that is read leaves an end of the bits. *)
  Lemma item_end s bits s' rest :
    good s -> item how s bits = Ok (s', rest) ->
    exists used, bits = used ++ rest.
  Proof.
    destruct s as [p out]. intros G H.
    destruct p as [|last|last todo|last|last litlen dist|]; cbn [item] in H.
    - destruct bits as [|last bits1]; [discriminate|].
      bind_in H x Hx. destruct x as [btype bits2]. cbv beta iota in H.
      apply read_number_ok in Hx. destruct Hx as [_ ->].
      exists (last :: number_bits 2 btype).
      destruct btype as [|[|[|btype]]]; inversion H; subst; reflexivity.
    - cbv zeta in H. bind_in H x Hx. destruct x as [len bits1].
      cbv beta iota in H. bind_in H y Hy. destruct y as [nlen bits2].
      cbv beta iota in H.
      apply read_number_ok in Hx, Hy. destruct Hx as [_ Ex].
      destruct Hy as [_ ->].
      destruct (nlen =? 2 ^ 16 - 1 - len); inversion H; subst.
      exists (firstn (length bits mod 8) bits
              ++ number_bits 16 len ++ number_bits 16 nlen).
      rewrite <- !app_assoc, <- Ex. symmetry. apply firstn_skipn.
    - destruct todo as [|todo']; [discriminate|].
      bind_in H x Hx. destruct x as [b bits1]. cbv beta iota in H.
      apply read_number_ok in Hx. destruct Hx as [_ ->].
      inversion H; subst. now exists (number_bits 8 b).
    - bind_in H x Hx. destruct x as [[litlen dist] middle].
      cbv beta iota in H. inversion H; subst; clear H.
      apply (read_dynamic_codes_ok how r) in Hx; [|exact Hfollows].
      apply dynamic_codes_frame in Hx. destruct Hx as [used [-> _]].
      now exists used.
    - change (a_table litlen /\ a_table dist) in G.
      destruct G as [[ll [Hl ->]] [dl [Hd' ->]]].
      bind_in H x Hx. destruct x as [s bits1]. cbv beta iota in H.
      apply read_symbol_ok in Hx. destruct Hx as [c [_ ->]].
      destruct (s <? 256); [inversion H; subst; now exists c|].
      destruct (s =? 256); [inversion H; subst; now exists c|].
      bind_in H x Hlen. destruct x as [len bits2]. cbv beta iota in H.
      bind_in H x Hd. destruct x as [d bits3]. cbv beta iota in H.
      bind_in H x Hdistance. destruct x as [distance bits4].
      cbv beta iota in H.
      apply read_table_ok in Hlen. destruct Hlen as [e1 [_ ->]].
      apply read_symbol_ok in Hd. destruct Hd as [c2 [_ ->]].
      apply read_table_ok in Hdistance. destruct Hdistance as [e2 [_ ->]].
      destruct (distance <=? Z.of_nat (length out))%Z; [|discriminate].
      inversion H; subst.
      exists (c ++ e1 ++ c2 ++ e2). now rewrite <- !app_assoc.
    - discriminate.
  Qed.

  (** A copy from too far back, when it is passed over for want of
      room, leaves an end of the bits. *)
  Lemma far_back_end p out bits bits' :
    good (p, out) -> far_back how (p, out) bits = Some bits' ->
    exists used, bits = used ++ bits'.
  Proof.
    intros G H.
    destruct p as [|last|last todo|last|last litlen dist|]; try discriminate.
    change (a_table litlen /\ a_table dist) in G.
    destruct G as [[ll [Hl ->]] [dl [Hd' ->]]].
    cbn [far_back] in H.
    destruct (read_symbol (code_table ll) bits) as [[sym bits1]| |] eqn:Hs;
      try discriminate.
    destruct (sym <? 257); [discriminate|].
    destruct (read_table (length_rows how) sym bits1) as [[len bits2]| |]
      eqn:Hlen; cbn [bind] in H; try discriminate.
    destruct (read_symbol (code_table dl) bits2) as [[d bits3]| |] eqn:Hd;
      cbn [bind] in H; try discriminate.
    destruct (read_table distance_table d bits3) as [[distance bits4]| |]
      eqn:Hdist; try discriminate.
    destruct (distance <=? Z.of_nat (length out))%Z; [discriminate|].
    inversion H; subst.
    apply read_symbol_ok in Hs. destruct Hs as [c [_ ->]].
    apply read_table_ok in Hlen. destruct Hlen as [e1 [_ ->]].
    apply read_symbol_ok in Hd. destruct Hd as [c2 [_ ->]].
    apply read_table_ok in Hdist. destruct Hdist as [e2 [_ ->]].
    exists (c ++ e1 ++ c2 ++ e2). now rewrite <- !app_assoc.
  Qed.

  (** What holds of everything the function of [Room.v] keeps: its
      place is one the readers can read from. *)
  Definition fine_kept (k : kept_state) : Prop := good (place_of k, []).

  Lemma fine_start : fine_kept room_start.
  Proof. exact I. Qed.

  (** A call with room leaves an end of the bits, and a place that is
      good. *)
  Lemma go_room_end rules : forall fuel p out pend far bits room
      stop' k' bits' room',
    good (p, []) ->
    go_room how rules fuel p out pend far bits room
    = Some (stop', k', bits', room') ->
    fine_kept k' /\ exists used, bits = used ++ bits'.
  Proof.
    assert (Stay : forall p (G : good (p, [])) out1 pend1 far1 bits,
              fine_kept (p, out1, pend1, far1)
              /\ exists used : list bool, bits = used ++ bits).
    { intros p G out1 pend1 far1 bits. split; [exact G | now exists []]. }
    induction fuel as [|f IH];
      intros p out pend far bits room stop' k' bits' room' G H;
      cbn [go_room] in H; cbv zeta in H;
      remember (Nat.min room (length pend)) as k eqn:Hk; clear Hk;
      (destruct (skipn k pend) as [|x pend1];
       [|inversion H; subst; now apply Stay]);
      (destruct far; [inversion H; subst; now apply Stay|]);
      (destruct (ended (p, out ++ firstn k pend));
       [inversion H; subst; now apply Stay|]);
      (destruct ((negb (reads_on rules) || (stored_waits rules && is_data p))
                 && (room - k =? 0));
       [inversion H; subst; now apply Stay|]);
      (destruct (item_z how (p, out ++ firstn k pend) bits)
         as [[[p1 out1] bits1]| |] eqn:It;
       [| inversion H; subst; now apply Stay
        | destruct (far_waits rules && (room - k =? 0));
          [destruct (far_back how (p, out ++ firstn k pend) bits)
             as [bits''|] eqn:Fb|];
          inversion H; subst; try (now apply Stay);
          (split; [exact G|]);
          exact (far_back_end p (out ++ firstn k pend) _ _ G Fb)]).
    - discriminate.
    - apply item_z_ok in It.
      assert (G1 : good (p1, [])).
      { exact (item_good how r Hfollows Hun (p, out ++ firstn k pend) _
                 (p1, out1) _ G It). }
      destruct (item_end (p, out ++ firstn k pend) _ _ _ G It) as [u1 ->].
      destruct (IH _ _ _ _ _ _ _ _ _ _ G1 H) as [F' [u2 ->]].
      split; [exact F'|]. exists (u1 ++ u2). now rewrite app_assoc.
  Qed.

  (** So the function of [Room.v] leaves an end of what it was given,
      from its start on: what [Call.v] asks. *)
  Theorem room_call_leaves_an_end rules :
    leaves_an_end (room_call how rules) fine_kept.
  Proof.
    intros k held given room stop k' rest room' F H.
    destruct k as [[[p out] pend] far]. unfold room_call in H.
    destruct (go_room_end _ _ _ _ _ _ _ _ _ _ _ _ F H) as [F' [used E]].
    split; [exact F'|]. now exists used.
  Qed.

  (** What [Call.v] proves under that condition, of the function in the
      decided shape over the function of [Room.v]. *)
  Definition slow_nothing_lost rules :=
    nothing_lost (room_call how rules) (refused_slow how) fine_kept
      (room_call_leaves_an_end rules).

  Definition slow_goes_on_the_same rules :=
    goes_on_the_same (room_call how rules) (refused_slow how) fine_kept
      (room_call_reads_bits how rules) (room_call_leaves_an_end rules).

  Definition slow_call_keeps_fine rules :=
    call_keeps_fine (room_call how rules) (refused_slow how) fine_kept
      (room_call_leaves_an_end rules).
End Ends.

(** For the two readings of the project. *)
Definition rfc_nothing_lost :=
  slow_nothing_lost rfc_checks rfc_1951 rfc_checks_follow rfc_unambiguous.
Definition zlib_nothing_lost :=
  slow_nothing_lost zlib_checks zlib_1_4 zlib_checks_follow zlib_unambiguous.
Definition rfc_goes_on_the_same :=
  slow_goes_on_the_same rfc_checks rfc_1951 rfc_checks_follow
    rfc_unambiguous.
Definition zlib_goes_on_the_same :=
  slow_goes_on_the_same zlib_checks zlib_1_4 zlib_checks_follow
    zlib_unambiguous.
