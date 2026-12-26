(** * A caller that gives [inflate] its input a byte at a time

    [feed_each] of [client.c] calls [inflate] once for each byte.  Every
    byte is put in the same buffer of one byte, so the input of each
    call is written over before the next call.

    Its proof has an invariant: after [i] bytes, the decoder is where it
    is when the bytes read before and the first [i] of these have been
    read.  The one contract [inflate_piece_spec] serves every call. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import inflate_clight.
Require Import Held PieceSpec.
Require client_clight.

Definition feed_each_spec : ident * funspec :=
 DECLARE client_clight._feed_each
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       src : val, shsrc : share, one : val, sh1 : share,
       outp : val, sho : share, m : Z,
       tin : Z, tout : Z, total : Z, wrap : Z,
       done : list Z, bytes : list Z
  PRE [ tptr tstream, tptr tuchar, tuint, tptr tuchar ]
    PROP (writable_share shs; readable_share shsrc; writable_share sh1;
          writable_share sho;
          0 < m <= Int.max_unsigned;
          Forall is_byte done; Forall is_byte bytes;
          Zlength done + Zlength bytes <= 5;
          stored_header (Znth 0 (done ++ bytes));
          (Zlength done + Zlength bytes = 5)%Z -> lengths_ok (done ++ bytes))
    PARAMS (strm; src; Vint (Int.repr (Zlength bytes)); one)
    SEP (field_at_ shs tstream [StructField _next_in] strm;
         field_at_ shs tstream [StructField _avail_in] strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr tin)) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at_ shs tstream [StructField _data_type] strm;
         between shs strm state zalloc zfree wrap total done;
         data_at shsrc (tarray tuchar (Zlength bytes))
           (map Vint (map Int.repr bytes)) src;
         data_at_ sh1 (tarray tuchar 1) one;
         data_at_ sho (tarray tuchar m) outp)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 0))
    SEP (field_at_ shs tstream [StructField _next_in] strm;
         field_at_ shs tstream [StructField _avail_in] strm;
         field_at shs tstream [StructField _total_in]
           (Vlong (Int64.repr (tin + Zlength bytes))) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at_ shs tstream [StructField _data_type] strm;
         between shs strm state zalloc zfree wrap total (done ++ bytes);
         data_at shsrc (tarray tuchar (Zlength bytes))
           (map Vint (map Int.repr bytes)) src;
         data_at_ sh1 (tarray tuchar 1) one;
         data_at_ sho (tarray tuchar m) outp).

Definition Geach : funspecs := [inflate_piece_spec].

(* The first byte of some of the bytes is the first byte of all. *)
Lemma first_of_prefix (done bytes : list Z) k :
  0 < Zlength done + k -> 0 <= k <= Zlength bytes ->
  Znth 0 (done ++ sublist 0 k bytes) = Znth 0 (done ++ bytes).
Proof.
  intros P K. destruct done as [ | d r ].
  - rewrite Zlength_nil in P. simpl. rewrite Znth_sublist by lia. reflexivity.
  - simpl. rewrite !Znth_0_cons. reflexivity.
Qed.

(* The bytes read grow by one. *)
Lemma one_more (done bytes : list Z) i : 0 <= i < Zlength bytes ->
  (done ++ sublist 0 i bytes) ++ [Znth i bytes]
  = done ++ sublist 0 (i + 1) bytes.
Proof.
  intros. rewrite <- app_assoc. f_equal.
  rewrite (sublist_split 0 i (i + 1)) by lia.
  rewrite (sublist_len_1 i) by lia. reflexivity.
Qed.

Lemma body_feed_each :
  semax_body Vprog Geach client_clight.f_feed_each feed_each_spec.
Proof.
  start_function.
  match goal with H : _ -> lengths_ok _ |- _ => rename H into OK end.
  match goal with H : stored_header _ |- _ => rename H into Hdr end.
  match goal with H : Forall is_byte bytes |- _ => rename H into Bb end.
  match goal with H : Forall is_byte done |- _ => rename H into Bd end.
  pose proof (Zlength_nonneg done) as Kd.
  pose proof (Zlength_nonneg bytes) as Kb.
  forward_for_simple_bound (Zlength bytes)
    (EX i : Z,
     PROP ()
     LOCAL (temp client_clight._strm strm; temp client_clight._src src;
            temp client_clight._n (Vint (Int.repr (Zlength bytes)));
            temp client_clight._one one)
     SEP (field_at_ shs tstream [StructField _next_in] strm;
          field_at_ shs tstream [StructField _avail_in] strm;
          field_at shs tstream [StructField _total_in]
            (Vlong (Int64.repr (tin + i))) strm;
          field_at shs tstream [StructField _next_out] outp strm;
          field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
          field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
          field_at_ shs tstream [StructField _data_type] strm;
          between shs strm state zalloc zfree wrap total
            (done ++ sublist 0 i bytes);
          data_at shsrc (tarray tuchar (Zlength bytes))
            (map Vint (map Int.repr bytes)) src;
          data_at_ sh1 (tarray tuchar 1) one;
          data_at_ sho (tarray tuchar m) outp))%assert.
  - (* before the loop: no byte of these has been read *)
    rewrite sublist_nil, app_nil_r, ?Z.add_0_r. entailer!.
  - (* one byte: it is copied to the buffer, and the call is made *)
    cbv beta.
    pose proof (byte_at bytes i Bb ltac:(lia)) as Bi.
    forward;
      [ entailer!;
        first [ rep_lia
              | cbv beta iota delta [is_int];
                rewrite Int.unsigned_repr by rep_lia; rep_lia
              | simpl; rewrite Int.unsigned_repr by rep_lia; rep_lia ]
      | ].
    forward.
    replace (upd_Znth 0 (default_val (tarray tuchar 1))
               (Vint (Int.zero_ext 8 (Int.repr (Znth i bytes)))))
      with (map Vint (map Int.repr [Znth i bytes]))
      by (rewrite zero_ext_inrange
            by (rewrite Int.unsigned_repr by rep_lia; simpl; lia);
          reflexivity).
    change (data_at sh1 (tarray tuchar 1))
      with (data_at sh1 (tarray tuchar (Zlength [Znth i bytes]))).
    forward. forward.
    (* what the call asks for *)
    assert (Forall is_byte (done ++ sublist 0 i bytes)) as B1
      by (apply Forall_app; split;
          [ assumption | apply bytes_sublist; assumption ]).
    assert (Forall is_byte [Znth i bytes]) as B2
      by (constructor; [ exact Bi | constructor ]).
    assert (0 < Zlength [Znth i bytes]) as P2 by (cbv; reflexivity).
    assert (Zlength (done ++ sublist 0 i bytes) + Zlength [Znth i bytes] <= 5)
      as N2
      by (change (Zlength [Znth i bytes]) with 1;
          rewrite Zlength_app, Zlength_sublist by lia; lia).
    assert (stored_header
              (Znth 0 ((done ++ sublist 0 i bytes) ++ [Znth i bytes])))
      as Hdr2
      by (rewrite one_more by lia; rewrite first_of_prefix by lia; exact Hdr).
    assert ((Zlength (done ++ sublist 0 i bytes) + Zlength [Znth i bytes] = 5)%Z
            -> lengths_ok ((done ++ sublist 0 i bytes) ++ [Znth i bytes]))
      as OK2.
    { change (Zlength [Znth i bytes]) with 1.
      rewrite Zlength_app, Zlength_sublist by lia. intros L.
      rewrite one_more by lia. rewrite sublist_same by lia.
      apply OK. lia. }
    idtac "REACHED: the call".
    (* the call: one byte, after the bytes read so far *)
    forward_call (strm, shs, state, zalloc, zfree, 0, one, sh1, outp, sho, m,
                  tin + i, tout, total, wrap,
                  done ++ sublist 0 i bytes, [Znth i bytes]);
      [ solve [ repeat split; auto; try rep_lia ] .. | ].
    idtac "REACHED: after the call".
    forward_if.
    all: try (exfalso; congruence).
    forward.
    (* the invariant holds after one more byte *)
    rewrite one_more by lia.
    change (Zlength [Znth i bytes]) with 1.
    rewrite <- ?Z.add_assoc.
    solve [ entailer! ].
  - (* after the loop: every byte has been read *)
    idtac "REACHED: after the loop".
    forward.
    rewrite sublist_same by lia.
    solve [ entailer! ].
Qed.
