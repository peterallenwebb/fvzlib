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

(** ** A union read by the other member: no value as the step stands,
    and proven by a rule

    The two members have the same type.  VST gives the member that was
    not written no value, and asks for a proof that no value is a
    number of the member's type.  There is none.

    But the two ways of writing the union's value describe the same
    memory, and Rocq sees that by computing.  With the value written
    the other way before the read, the contract is proven. *)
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
  idtac "probe: union read by the other member, as the step stands: no value".
Abort.

Lemma by_either_member : forall sh (v : val) p,
  data_at sh tboth (inl v) p = data_at sh tboth (inr v) p.
Proof. reflexivity. Qed.

Lemma body_other_member :
  semax_body Vprog [] f_other_member other_member_spec.
Proof.
  start_function.
  forward.
  replace (Int.zero_ext 16 (Int.repr 7)) with (Int.repr 7)
    by (apply Int.same_if_eq; vm_compute; reflexivity).
  rewrite by_either_member.
  forward.
  forward.
  cancel.
Qed.
Goal True.
  idtac "probe: union read by the other member, by a rule: proven".
Abort.

(** ** The same in a table of pairs of unions: proven by a rule

    This is the shape of the compressor's trees.  [Unions.v] proves the
    rule for zlib's own type.  Here it is proven for the probe's, and
    used. *)
Definition tpair := Tstruct _pair noattr.

Definition held (u : val + val) : val :=
  match u with inl v | inr v => v end.
Definition alike (a b : (val + val) * (val + val)) : Prop :=
  held (fst a) = held (fst b) /\ held (snd a) = held (snd b).

Lemma alike_same : forall a, alike a a.
Proof. intros; split; reflexivity. Qed.

Lemma pair_by_either_member : forall sh (a b : (val + val) * (val + val)),
  alike a b -> data_at_rec sh tpair a = data_at_rec sh tpair b.
Proof.
  intros sh [[a1 | a1] [a2 | a2]] [[b1 | b1] [b2 | b2]] [E1 E2];
    simpl in E1, E2; subst; reflexivity.
Qed.

Lemma table_by_either_member :
  forall sh n (l l' : list (reptype tpair)) p,
  Zlength l = Zlength l' ->
  (forall i, alike (Znth i l) (Znth i l')) ->
  data_at sh (tarray tpair n) l p = data_at sh (tarray tpair n) l' p.
Proof.
  intros sh n l l' p LEN ALIKE.
  unfold data_at, field_at. f_equal.
  unfold at_offset.
  rewrite !data_at_rec_eq.
  simpl.
  assert (forall x : list (reptype tpair),
            @unfold_reptype _ (tarray tpair n) x = x) as UNF
    by (intro; apply JMeq_eq; apply (unfold_reptype_JMeq (tarray tpair n))).
  rewrite !UNF.
  apply array_pred_ext; [ exact LEN | ].
  intros i I.
  unfold at_offset.
  rewrite (pair_by_either_member sh _ _ (ALIKE (i - 0))).
  reflexivity.
Qed.

Lemma alike_upd : forall (l : list (reptype tpair)) k a b,
  alike a b ->
  forall i, alike (Znth i (upd_Znth k l a)) (Znth i (upd_Znth k l b)).
Proof.
  intros l k a b AB i.
  destruct (Z_lt_dec k 0) as [K0 | K0];
    [ rewrite !upd_Znth_out_of_range by lia; apply alike_same | ].
  destruct (Z_lt_dec k (Zlength l)) as [KL | KL];
    [ | rewrite !upd_Znth_out_of_range by lia; apply alike_same ].
  destruct (Z.eq_dec i k) as [-> | IK];
    [ rewrite !upd_Znth_same by lia; exact AB | ].
  destruct (Z_lt_dec i 0) as [I0 | I0];
    [ rewrite !Znth_underflow by lia; apply alike_same | ].
  destruct (Z_lt_dec i (Zlength l)) as [IL | IL];
    [ rewrite !upd_Znth_diff by lia; apply alike_same
    | rewrite !Znth_overflow by (rewrite upd_Znth_Zlength by lia; lia);
      apply alike_same ].
Qed.

Definition in_a_table_spec : ident * funspec :=
 DECLARE _in_a_table
  WITH t : val
  PRE [ tptr tpair ] PROP () PARAMS (t) SEP (data_at_ Tsh (tarray tpair 2) t)
  POST [ tushort ] PROP () RETURN (Vint (Int.repr 7))
    SEP (data_at_ Tsh (tarray tpair 2) t).

Lemma body_in_a_table : semax_body Vprog [] f_in_a_table in_a_table_spec.
Proof.
  start_function.
  forward.
  replace (Int.zero_ext 16 (Int.repr 7)) with (Int.repr 7)
    by (apply Int.same_if_eq; vm_compute; reflexivity).
  (* the entry written by its first member, taken as written by its
     second *)
  match goal with
  | |- context [data_at Tsh (tarray tpair 2)
                  (upd_Znth 1 ?l (inl ?v, ?s)) t] =>
      rewrite (table_by_either_member Tsh 2
                 (upd_Znth 1 l (inl v, s)) (upd_Znth 1 l (inr v, s)));
      [ | rewrite !upd_Znth_Zlength by (cbv; split; congruence); reflexivity
        | apply alike_upd; split; reflexivity ]
  end.
  forward.
  forward.
  cancel.
Qed.
Goal True.
  idtac "probe: table of unions read by the other member, by a rule: proven".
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
