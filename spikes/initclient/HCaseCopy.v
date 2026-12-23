(** Copied on 2026-12-22 from [spikes/pieces/CaseCopy.v], with one change:
    the state is held with a share of its own, [sht], beside the
    stream's, [shs].  The contract proven from these pieces is
    [inflate_raw_stored_spec] of [InitContracts.v].  The comment that
    follows is the original's. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import Pieces HState.

(** * The cases COPY_ and COPY *)

(** COPY_ sets the mode to COPY and runs on into that case. *)
Lemma copy_runs_on {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         last hold bits have next left put lenv IN OUT MORE R,
  writable_share shs -> writable_share sht ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 16194 last hold bits have next left put lenv IN OUT MORE)
    case_copy_
    {| RA_normal :=
         loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
           0 16195 last hold bits have next left put lenv IN OUT MORE;
       RA_break := FF; RA_continue := FF; RA_return := R |}.
Proof.
  intros.
  unfold loop_at, case_copy_.
  abbreviate_semax.
  forward. entailer!.
Qed.

(** COPY, where the stored length [n] is not 0, and there are that many
    bytes of input and that much room.  [IN] is those bytes, at [next],
    and [OUT] is that room, at [put].  The case copies the bytes by
    [memcpy], moves the pointers and the counts on by [n], sets the
    stored length to 0, and ends by a [break]. *)
Lemma copy_some {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         shi sho d n last have next left put MORE R,
  writable_share shs -> writable_share sht -> readable_share shi -> writable_share sho ->
  isptr next -> isptr put ->
  Zlength d = n -> 0 < n ->
  n <= have -> have <= Int.max_unsigned ->
  n <= left -> left <= Int.max_unsigned ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 16195 last 0 0 have next left put (Vint (Int.repr n))
       (data_at shi (tarray tuchar n) (vals d) next)
       (data_at_ sho (tarray tuchar n) put) MORE)
    case_copy
    {| RA_normal := FF;
       RA_break :=
         loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
           0 16195 last 0 0 (have - n) (offset_val n next) (left - n)
           (offset_val n put) (Vint (Int.repr 0))
           (data_at shi (tarray tuchar n) (vals d) next)
           (data_at sho (tarray tuchar n) (vals d) put) MORE;
       RA_continue := FF;
       RA_return := R |}.
Proof.
  intros until R.
  intros Wshs Wsht Rshi Wsho Pnext Pput LEN NPOS NH HM NL LM.
  unfold loop_at, case_copy.
  abbreviate_semax.
  step.
  branch; [ | dead ].
  branch; [ dead | ].
  branch; [ dead | ].
  branch; [ dead | ].
  forward_call (shi, sho, put, next, n, map Int.repr d).
  step. step. step. step.
  step. step.
  holds _have (Vint (Int.repr (have - n)))
    ltac:(f_equal; rewrite sub_repr; reflexivity).
  rewrite (bytes_next next n) by (first [ assumption | rep_lia ]).
  holds _left (Vint (Int.repr (left - n)))
    ltac:(f_equal; rewrite sub_repr; reflexivity).
  rewrite (bytes_next put n) by (first [ assumption | rep_lia ]).
  match goal with
  | |- context [field_at sht tstate [StructField _length] ?v state] =>
      replace v with (Vint (Int.repr 0))
        by (f_equal; rewrite Int.sub_idem; reflexivity)
  end.
  forward.
  entailer!.
Qed.

(** COPY, where the stored length is 0.  The case sets the mode to TYPE
    and ends by a [break]. *)
Lemma copy_none {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         last hold bits have next left put IN OUT MORE R,
  writable_share shs -> writable_share sht ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 16195 last hold bits have next left put (Vint (Int.repr 0))
       IN OUT MORE)
    case_copy
    {| RA_normal := FF;
       RA_break :=
         loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
           0 16191 last hold bits have next left put (Vint (Int.repr 0))
           IN OUT MORE;
       RA_continue := FF;
       RA_return := R |}.
Proof.
  intros.
  unfold loop_at, case_copy.
  abbreviate_semax.
  step.
  branch; [ dead | ].
  step.
  forward.
  entailer!.
Qed.
