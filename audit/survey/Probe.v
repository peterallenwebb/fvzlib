(** * The smallest examples, given to the verifier

    [probe.c] has one small function for each thing that zlib does
    outside [adler32.c] and that a count of [Counts.v] finds.  Here VST
    is tried on each.  This file compiles only if VST does to each what
    is said of it here: a step that is said to be refused is under
    [Fail], and where a step leaves something to prove, the goal is
    matched.  Each line it prints begins "probe:", and
    tools/check_survey.py holds them to the table. *)

Require Import VST.floyd.proofauto.
Require Import probe_clight.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Definition tboth := Tunion _both noattr.

(** ** A union read by the member that was written: proven *)
Definition same_member_spec : ident * funspec :=
 DECLARE _same_member
  WITH u : val
  PRE [ tptr tboth ] PROP () PARAMS (u) SEP (data_at_ Tsh tboth u)
  POST [ tushort ] PROP () RETURN (Vint (Int.repr 7))
    SEP (data_at_ Tsh tboth u).

Lemma body_same_member : semax_body Vprog [] f_same_member same_member_spec.
Proof.
  start_function.
  forward.
  replace (Int.zero_ext 16 (Int.repr 7)) with (Int.repr 7)
    by (apply Int.same_if_eq; vm_compute; reflexivity).
  forward.
  forward.
  cancel.
Qed.
Goal True. idtac "probe: union read by the member written: proven". Abort.

(** ** A union read by the other member: no value

    The two members have the same type.  VST gives the member that was
    not written no value, and asks for a proof that no value is a
    number of the member's type.  There is none. *)
Definition other_member_spec : ident * funspec :=
 DECLARE _other_member
  WITH u : val
  PRE [ tptr tboth ] PROP () PARAMS (u) SEP (data_at_ Tsh tboth u)
  POST [ tushort ] PROP () RETURN (Vint (Int.repr 7))
    SEP (data_at_ Tsh tboth u).

Example no_value_is_no_number : tc_val tushort Vundef = False.
Proof. reflexivity. Qed.

Goal semax_body Vprog [] f_other_member other_member_spec.
Proof.
  start_function.
  forward.
  forward.
  lazymatch goal with
  | |- _ |-- local (liftx (tc_val tushort Vundef)) => idtac
  end.
  idtac "probe: union read by the other member: no value".
Abort.

(** ** Bytes read as a word: refused *)
Definition as_word_spec : ident * funspec :=
 DECLARE _as_word
  WITH p : val, bytes : list Z
  PRE [ tptr tuchar ]
    PROP (Zlength bytes = 8) PARAMS (p)
    SEP (data_at Tsh (tarray tuchar 8) (map Vint (map Int.repr bytes)) p)
  POST [ tulong ] EX w : val, PROP () RETURN (w)
    SEP (data_at Tsh (tarray tuchar 8) (map Vint (map Int.repr bytes)) p).

Goal semax_body Vprog [] f_as_word as_word_spec.
Proof.
  start_function.
  Fail forward.
  idtac "probe: bytes read as a word: refused".
Abort.

(** ** The first byte of a number: refused *)
Definition first_byte_spec : ident * funspec :=
 DECLARE _first_byte
  WITH u : unit
  PRE [ ] PROP () PARAMS () SEP ()
  POST [ tint ] EX r : val, PROP () RETURN (r) SEP ().

Goal semax_body Vprog [] f_first_byte first_byte_spec.
Proof.
  start_function.
  forward.
  Fail forward.
  idtac "probe: first byte of a number: refused".
Abort.

(** ** A pointer made into a number and masked: only if it is null

    VST asks for a proof that the pointer is zero.  For a pointer that
    points somewhere there is none. *)
Definition low_bits_spec : ident * funspec :=
 DECLARE _low_bits
  WITH p : val
  PRE [ tptr tuchar ] PROP (isptr p) PARAMS (p) SEP ()
  POST [ tint ] EX r : val, PROP () RETURN (r) SEP ().

Goal semax_body Vprog [] f_low_bits low_bits_spec.
Proof.
  start_function.
  forward.
  lazymatch goal with
  | |- _ |-- denote_tc_iszero p => idtac
  end.
  idtac "probe: pointer masked as a number: asks that it be null".
Abort.

(** ** Two pointers compared for order: only if they are in one object

    VST asks for a proof that the two point into the same block of
    memory.  Here they are given as two objects. *)
Definition before_spec : ident * funspec :=
 DECLARE _before
  WITH p : val, q : val
  PRE [ tptr tuchar, tptr tuchar ]
    PROP () PARAMS (p; q)
    SEP (data_at_ Tsh tuchar p; data_at_ Tsh tuchar q)
  POST [ tint ] EX r : val, PROP () RETURN (r)
    SEP (data_at_ Tsh tuchar p; data_at_ Tsh tuchar q).

Goal semax_body Vprog [] f_before before_spec.
Proof.
  start_function.
  forward.
  lazymatch goal with
  | |- _ |-- denote_tc_test_order p q => idtac
  end.
  idtac "probe: pointers compared for order: asks that they be in one object".
Abort.
