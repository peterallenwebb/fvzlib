(** * A caller that gives [inflate] its input in two pieces

    [feed2] of [client.c] calls [inflate] twice.  The first piece is in
    one buffer and the second in another, and between the calls the
    function writes over the start of the first buffer.  The second
    call is given other room for output than the first: the stream's
    [next_out] and [avail_out] are set to a second buffer before it.
    So the second call has an input buffer and an output buffer of its
    own.  The first room for output is not given to the second call at
    all: the caller keeps it.

    In this slice of [inflate] nothing is written.  So what the proof
    shows of the output is that the state between the calls does not
    hold the first room.  It shows nothing of output carried from one
    room to another.

    Its proof uses the one contract [inflate_piece_spec] for both calls.
    What the first call leaves is given to the second as it is.

    [inflate] in the client is the function clightgen gives for
    [inflate.c] alone, and the structures are the same: both by
    computing.  The contract is proven for that function with its jumps
    removed and its structure copies split. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import inflate_clight.
Require Import Held PieceSpec.
Require client_clight.

Example inflate_same : client_clight.f_inflate = inflate_clight.f_inflate.
Proof. vm_compute. reflexivity. Qed.

Example composites_same :
  client_clight.composites = inflate_clight.composites.
Proof. vm_compute. reflexivity. Qed.

Definition feed2_spec : ident * funspec :=
 DECLARE client_clight._feed2
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       a : val, sha : share, b : val, shb : share,
       outp : val, sho : share, m : Z,
       outp2 : val, sho2 : share, m2 : Z,
       tin : Z, tout : Z, total : Z, wrap : Z,
       done : list Z, first : list Z, second : list Z
  PRE [ tptr tstream, tptr tuchar, tuint, tptr tuchar, tuint,
        tptr tuchar, tuint ]
    PROP (writable_share shs; writable_share sha; readable_share shb;
          writable_share sho; writable_share sho2;
          0 < m <= Int.max_unsigned; 0 < m2 <= Int.max_unsigned;
          Forall is_byte done; Forall is_byte first; Forall is_byte second;
          0 < Zlength first; 0 < Zlength second;
          Zlength done + Zlength first + Zlength second <= 5;
          stored_header (Znth 0 (done ++ first ++ second));
          (Zlength done + Zlength first + Zlength second = 5)%Z ->
          lengths_ok (done ++ first ++ second))
    PARAMS (strm; a; Vint (Int.repr (Zlength first));
            b; Vint (Int.repr (Zlength second));
            outp2; Vint (Int.repr m2))
    SEP (field_at_ shs tstream [StructField _next_in] strm;
         field_at_ shs tstream [StructField _avail_in] strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr tin)) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at_ shs tstream [StructField _data_type] strm;
         between shs strm state zalloc zfree wrap total done;
         data_at sha (tarray tuchar (Zlength first))
           (map Vint (map Int.repr first)) a;
         data_at shb (tarray tuchar (Zlength second))
           (map Vint (map Int.repr second)) b;
         data_at_ sho (tarray tuchar m) outp;
         data_at_ sho2 (tarray tuchar m2) outp2)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 0))
    SEP (field_at shs tstream [StructField _next_in]
           (offset_val (Zlength second) b) strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr 0)) strm;
         field_at shs tstream [StructField _total_in]
           (Vlong (Int64.repr (tin + Zlength first + Zlength second))) strm;
         field_at shs tstream [StructField _next_out] outp2 strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m2)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _data_type]
           (Vint (Int.repr (bits_after (done ++ first ++ second)
                            + 64 * last_after (done ++ first ++ second))))
           strm;
         between shs strm state zalloc zfree wrap total
           (done ++ first ++ second);
         data_at_ sha (tarray tuchar (Zlength first)) a;
         data_at shb (tarray tuchar (Zlength second))
           (map Vint (map Int.repr second)) b;
         data_at_ sho (tarray tuchar m) outp;
         data_at_ sho2 (tarray tuchar m2) outp2).

Definition Gfeed : funspecs := [inflate_piece_spec].

Lemma body_feed2 :
  semax_body Vprog Gfeed client_clight.f_feed2 feed2_spec.
Proof.
  start_function.
  match goal with H : _ -> lengths_ok _ |- _ => rename H into OK end.
  match goal with H : stored_header _ |- _ => rename H into Hdr end.
  pose proof (Zlength_nonneg done) as Kd.
  (* what the first call asks for *)
  assert (stored_header (Znth 0 (done ++ first))) as Hdr1.
  { replace (Znth 0 (done ++ first))
      with (Znth 0 (done ++ first ++ second)); [ exact Hdr | ].
    rewrite app_assoc. apply first_done. rewrite Zlength_app. lia. }
  assert ((Zlength done + Zlength first = 5)%Z -> lengths_ok (done ++ first))
    as OK1 by (intros; lia).
  (* what the second call asks for *)
  assert (Forall is_byte (done ++ first)) as B2
    by (apply Forall_app; split; assumption).
  assert (Zlength (done ++ first) + Zlength second <= 5) as N2
    by (rewrite Zlength_app; lia).
  assert (stored_header (Znth 0 ((done ++ first) ++ second))) as Hdr2
    by (rewrite <- app_assoc; exact Hdr).
  assert ((Zlength (done ++ first) + Zlength second = 5)%Z ->
          lengths_ok ((done ++ first) ++ second)) as OK2
    by (rewrite Zlength_app, <- app_assoc; intros; apply OK; lia).
  forward. forward.
  idtac "REACHED: the first call".
  (* the first call: the bytes [first], after [done] *)
  forward_call (strm, shs, state, zalloc, zfree, 0, a, sha, outp, sho, m,
                tin, tout, total, wrap, done, first);
    [ solve [ repeat split; auto; try rep_lia ] .. | ].
  forward_if.
  all: try (exfalso; congruence).
  idtac "REACHED: after the first call".
  (* the first buffer is written over *)
  forward.
  forward. forward.
  (* the second room for output *)
  forward. forward.
  idtac "REACHED: the second call".
  (* the second call: the bytes [second], after [done ++ first], with
     the second room for output *)
  forward_call (strm, shs, state, zalloc, zfree, 0, b, shb,
                outp2, sho2, m2,
                tin + Zlength first, tout, total, wrap,
                done ++ first, second);
    [ solve [ repeat split; auto; try rep_lia ] .. | ].
  idtac "REACHED: after the second call".
  forward.
  rewrite <- ?app_assoc.
  solve [ entailer! ].
Qed.
