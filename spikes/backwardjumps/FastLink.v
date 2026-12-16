(** * A contract for [inflate_fast], with its jumps made into loops

    The function is the one [LoopsMade.v] makes from what clightgen
    gives: [inflate_fast] of [inffast.c], with each of its two backward
    jumps made into a loop.

    The contract covers one kind of call.  The first bit of the input
    chooses an entry of the length table that is a link to a second
    table, and the next bit chooses there the entry for the end of the
    block.  The function then reads one byte, sets the mode to the one
    that looks for the next block, and returns.

    The link is the case that the jump to [dolen] was written for.  The
    proof goes round the loop made at [dolen] once, by the [continue]
    that was the jump, and leaves it by a [break] that sets the flag.

    The contract is ours, and no one has read it.  That the
    transformation keeps the behaviour of the function is not proven. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Loopify LoopsMade.
Require Import inffast_clight.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Abbreviation tstream := (Tstruct _z_stream_s noattr).
Abbreviation tstate := (Tstruct _inflate_state noattr).
Abbreviation tcode := (Tstruct __1195 noattr).

(** VST's first check accepts the function, as it did before the loops
    were made: that check does not look for a jump. *)
Example loops_accepted :
  (verdict_of (fn_body f_inflate_fast),
   verdict_of (fn_body f_inflate_fast_loops)) = (Accepted, Accepted).
Proof. vm_compute. reflexivity. Qed.

(** Two entries of a table.  A link: one bit is used, one more bit
    indexes the second table, which begins at entry 2.  The end of the
    block: one bit is used. *)
Definition link_entry : reptype tcode :=
  (Vint (Int.repr 1), (Vint (Int.repr 1), Vint (Int.repr 2))).
Definition end_entry : reptype tcode :=
  (Vint (Int.repr 96), (Vint (Int.repr 1), Vint (Int.repr 0))).

(** The stream and the state are given field by field, and only the
    fields that the function reads or writes on this path.  The input is
    [n] bytes, of which the first is 1 and the second is 0.  The output
    is room for [m] bytes.  The length table has three entries. *)
Definition inflate_fast_link_spec : ident * funspec :=
 DECLARE _inflate_fast
  WITH strm : val, start : Z, state : val, shs : share,
       inp : val, shi : share, n : Z, rest : list val,
       outp : val, sho : share, m : Z,
       lcode : val, shc : share, e0 : reptype tcode, dcode : val,
       wsize : Z, whave : Z, wnext : Z, window : val, db : Z, mode : Z
  PRE [ tptr tstream, tuint ]
    PROP (writable_share shs; readable_share shi; writable_share sho;
          readable_share shc;
          6 <= n <= Int.max_unsigned; Zlength rest = n - 2;
          258 <= m <= Int.max_unsigned; 0 <= db < 32;
          is_pointer_or_null window; is_pointer_or_null dcode)
    PARAMS (strm; Vint (Int.repr start))
    SEP (field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr n)) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstate [StructField _mode] (Vint (Int.repr mode)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr wsize)) state;
         field_at shs tstate [StructField _whave] (Vint (Int.repr whave)) state;
         field_at shs tstate [StructField _wnext] (Vint (Int.repr wnext)) state;
         field_at shs tstate [StructField _window] window state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _lencode] lcode state;
         field_at shs tstate [StructField _distcode] dcode state;
         field_at shs tstate [StructField _lenbits] (Vint (Int.repr 1)) state;
         field_at shs tstate [StructField _distbits] (Vint (Int.repr db)) state;
         data_at shi (tarray tuchar n)
                 (Vint (Int.repr 1) :: Vint (Int.repr 0) :: rest) inp;
         data_at_ sho (tarray tuchar m) outp;
         data_at shc (tarray tcode 3) [e0; link_entry; end_entry] lcode)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (field_at shs tstream [StructField _next_in] (offset_val 1 inp) strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr (n - 1))) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16191)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr wsize)) state;
         field_at shs tstate [StructField _whave] (Vint (Int.repr whave)) state;
         field_at shs tstate [StructField _wnext] (Vint (Int.repr wnext)) state;
         field_at shs tstate [StructField _window] window state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 6)) state;
         field_at shs tstate [StructField _lencode] lcode state;
         field_at shs tstate [StructField _distcode] dcode state;
         field_at shs tstate [StructField _lenbits] (Vint (Int.repr 1)) state;
         field_at shs tstate [StructField _distbits] (Vint (Int.repr db)) state;
         data_at shi (tarray tuchar n)
                 (Vint (Int.repr 1) :: Vint (Int.repr 0) :: rest) inp;
         data_at_ sho (tarray tuchar m) outp;
         data_at shc (tarray tcode 3) [e0; link_entry; end_entry] lcode).

(** ** Pointers into a buffer of bytes

    Small facts that the proof needs where the function moves a pointer
    along a buffer, compares two such pointers, or takes their
    difference.  None is about the loops. *)

(* A pointer moved on by one byte, and by a count less a small number. *)
Lemma byte_next p : isptr p ->
  force_val (sem_binary_operation' Oadd (tptr tuchar) tint p (Vint (Int.repr 1)))
  = offset_val 1 p.
Proof. intros. destruct p; try contradiction. reflexivity. Qed.

Lemma byte_far p n k : isptr p -> 0 <= k <= n -> n <= Int.max_unsigned ->
  force_val (sem_binary_operation' Oadd (tptr tuchar) tuint p
     (eval_binop Osub tuint tint (Vint (Int.repr n)) (Vint (Int.repr k))))
  = offset_val (n - k) p.
Proof.
  intros. destruct p; try contradiction. simpl. f_equal. f_equal.
  change (Ptrofs.repr 1) with Ptrofs.one.
  rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  unfold Ptrofs.of_intu, Ptrofs.of_int.
  rewrite sub_repr, Int.unsigned_repr by lia. reflexivity.
Qed.

(* A pointer into a buffer of bytes, or one past its end, may be compared. *)
Lemma buffer_weak sh n (v : list val) p i :
  readable_share sh -> 0 < n -> 0 <= i <= n ->
  data_at sh (tarray tuchar n) v p |-- weak_valid_pointer (offset_val i p).
Proof.
  intros. sep_apply (data_at_memory_block sh (tarray tuchar n) v p).
  apply memory_block_weak_valid_pointer; [ simpl; lia | simpl; lia | auto ].
Qed.

(* What the comparison of two such pointers says. *)
Lemma order_true n p i j :
  field_compatible (tarray tuchar n) [] p -> 0 <= i <= n -> 0 <= j <= n ->
  typed_true tint (force_val (sem_cmp_pp Clt (offset_val i p) (offset_val j p)))
  -> i < j.
Proof.
  intros F Hi Hj T. assert (isptr p) by (destruct F; assumption).
  apply (ptr_comparison_lt_iff tuchar n p i j); auto; [ simpl; lia | ].
  rewrite !arr_field_address0 by auto. simpl sizeof. rewrite !Z.mul_1_l. exact T.
Qed.
Lemma order_false n p i j :
  field_compatible (tarray tuchar n) [] p -> 0 <= i <= n -> 0 <= j <= n ->
  typed_false tint (force_val (sem_cmp_pp Clt (offset_val i p) (offset_val j p)))
  -> i >= j.
Proof.
  intros F Hi Hj T. assert (isptr p) by (destruct F; assumption).
  destruct (Z_lt_ge_dec i j) as [L | G]; [ | exact G ].
  apply (ptr_comparison_lt_iff tuchar n p i j) in L; auto; [ | simpl; lia ].
  rewrite !arr_field_address0 in L by auto. simpl sizeof in L.
  rewrite !Z.mul_1_l in L.
  unfold typed_true, typed_false in *. rewrite L in T. discriminate.
Qed.

(* The same, where the first pointer is the start of the buffer. *)
Lemma order_true0 n p j :
  field_compatible (tarray tuchar n) [] p -> 0 <= j <= n ->
  typed_true tint (force_val (sem_cmp_pp Clt p (offset_val j p))) -> 0 < j.
Proof.
  intros F Hj T. apply (order_true n p 0 j); auto; try lia.
  rewrite isptr_offset_val_zero by (destruct F; assumption). exact T.
Qed.
Lemma order_false0 n p j :
  field_compatible (tarray tuchar n) [] p -> 0 <= j <= n ->
  typed_false tint (force_val (sem_cmp_pp Clt p (offset_val j p))) -> 0 >= j.
Proof.
  intros F Hj T. apply (order_false n p 0 j); auto; try lia.
  rewrite isptr_offset_val_zero by (destruct F; assumption). exact T.
Qed.

(* The difference of two such pointers. *)
Lemma ptr_diff n p i j :
  field_compatible (tarray tuchar n) [] p -> 0 <= i <= j -> j <= n ->
  force_val (sem_sub_pp tuchar (offset_val j p) (offset_val i p))
  = Vlong (Int64.repr (j - i)).
Proof.
  intros F Hi Hj. assert (isptr p) by (destruct F; assumption).
  destruct F as (_ & _ & SZ & _). destruct p; try contradiction.
  simpl in SZ. simpl.
  unfold sem_sub_pp. rewrite if_true by reflexivity. simpl.
  rewrite (Ptrofs.add_commut i0 (Ptrofs.repr j)),
          (Ptrofs.add_commut i0 (Ptrofs.repr i)).
  rewrite Ptrofs.sub_shifted.
  unfold Ptrofs.sub. rewrite !Ptrofs.unsigned_repr by rep_lia.
  change (Ptrofs.repr 1) with Ptrofs.one.
  rewrite Ptrofs.divs_one by (vm_compute; reflexivity).
  unfold Vptrofs. simpl. unfold Ptrofs.to_int64.
  rewrite Ptrofs.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma ptr_diff0 n p j :
  field_compatible (tarray tuchar n) [] p -> 0 <= j <= n ->
  force_val (sem_sub_pp tuchar (offset_val j p) p) = Vlong (Int64.repr j).
Proof.
  intros F Hj. assert (isptr p) by (destruct F; assumption).
  rewrite <- (isptr_offset_val_zero p) at 2 by assumption.
  rewrite (ptr_diff n) by (auto; lia). f_equal. f_equal. lia.
Qed.

(* A small number and such a difference, added and subtracted. *)
Lemma add_left k d : 0 <= k <= Int.max_signed ->
  force_val (sem_binary_operation' Oadd tint tlong (Vint (Int.repr k))
               (Vlong (Int64.repr d)))
  = Vlong (Int64.repr (k + d)).
Proof.
  intros. simpl. rewrite Int.signed_repr by rep_lia. rewrite add64_repr.
  reflexivity.
Qed.
Lemma sub_left k d : 0 <= k <= Int.max_signed ->
  force_val (sem_binary_operation' Osub tint tlong (Vint (Int.repr k))
               (Vlong (Int64.repr d)))
  = Vlong (Int64.repr (k - d)).
Proof.
  intros. simpl. rewrite Int.signed_repr by rep_lia. rewrite sub64_repr.
  reflexivity.
Qed.

Lemma buffer_weak_ sh n p i :
  readable_share sh -> 0 < n -> 0 <= i <= n ->
  data_at_ sh (tarray tuchar n) p |-- weak_valid_pointer (offset_val i p).
Proof. intros. apply buffer_weak; auto. Qed.

(** ** Tactics *)

(* Find the buffer among the things that are owned. *)
Ltac readable := first [ assumption | apply writable_readable; assumption ].
Ltac in_buffer :=
  match goal with
  | |- _ |-- weak_valid_pointer (offset_val _ ?p) =>
      repeat match goal with
        | |- data_at _ (tarray tuchar _) _ p |-- _ =>
            apply buffer_weak; [ readable | lia | lia ]
        | |- data_at_ _ (tarray tuchar _) p |-- _ =>
            apply buffer_weak_; [ readable | lia | lia ]
        | |- _ * data_at _ (tarray tuchar _) _ p |-- _ =>
            apply sepcon_weak_valid_pointer2
        | |- _ * data_at_ _ (tarray tuchar _) p |-- _ =>
            apply sepcon_weak_valid_pointer2
        | |- _ * _ |-- _ => apply sepcon_weak_valid_pointer1
        end
  end.

(* Two pointers into one buffer may be ordered. *)
Ltac ordered :=
  match goal with
  | |- _ |-- denote_tc_test_order (offset_val _ _) _ => idtac
  | |- _ |-- denote_tc_test_order ?a ?b =>
      replace (denote_tc_test_order a b)
        with (denote_tc_test_order (offset_val 0 a) b)
        by (rewrite isptr_offset_val_zero; auto)
  end;
  rewrite isptr_denote_tc_test_order by (apply isptr_offset_val'; assumption);
  unfold test_order_ptrs; rewrite sameblock_offset_val by assumption;
  apply andp_right; in_buffer.

(* The check that a difference of two pointers, and a small number added to
   it or taken from it, are defined. *)
Ltac diff_defined :=
  entailer!;
  match goal with
  | F : field_compatible (tarray tuchar ?k) [] ?p
    |- context [sem_sub_pp tuchar (offset_val ?j ?p) (offset_val ?i ?p)] =>
      rewrite (ptr_diff k p i j) by first [ exact F | lia ];
      rewrite sameblock_offset_val by auto
  | F : field_compatible (tarray tuchar ?k) [] ?p
    |- context [sem_sub_pp tuchar (offset_val ?j ?p) ?p] =>
      rewrite (ptr_diff0 k p j) by first [ exact F | lia ];
      rewrite sameblock_symm by (apply isptr_offset_val_sameblock; auto)
  end;
  apply andp_right; apply prop_right;
  [ rewrite Int64.signed_repr by rep_lia; rep_lia | simpl; auto ].
Ltac as_diff :=
  match goal with
  | |- context [eval_binop Osub (tptr tuchar) (tptr tuchar) ?a ?b] =>
      change (eval_binop Osub (tptr tuchar) (tptr tuchar) a b)
        with (force_val (sem_sub_pp tuchar a b))
  end.

(* One statement, with the check that a shift is by fewer bits than the
   word has, where there is one. *)
Ltac side :=
  entailer!; try (change (Int.unsigned Int.iwordsize) with 32); try lia.
Ltac step := first [ forward; [ ] | forward; [ solve [side] | ] ].
(* A test that is followed by more code: the code is taken into both
   branches, so that no state has to be written down for the join. *)
Ltac branch := repeat apply seq_assoc1; apply semax_if_seq; forward_if.

(* An equation between two values with no variable in them. *)
Ltac closed :=
  repeat match goal with
         | |- Vint _ = Vint _ => f_equal
         | |- Vlong _ = Vlong _ => f_equal
         end;
  first [ apply Int.same_if_eq | apply Int64.same_if_eq
        | apply Ptrofs.same_if_eq ];
  vm_compute; reflexivity.
(* A branch that the values rule out. *)
Ltac absurd :=
  first [ lia
        | match goal with H : _ <> _ |- _ => exfalso; apply H; closed end
        | match goal with
          | H : @eq int _ _ |- _ =>
              apply (f_equal Int.unsigned) in H; vm_compute in H; discriminate H
          end ].
(* The same, for a pointer that is a table and a fixed distance into it. *)
Ltac closed_from p :=
  destruct p; try contradiction; simpl; rewrite ?Ptrofs.add_assoc;
  f_equal; f_equal; closed.
(* What a load from the table gives. *)
Ltac entries e0 :=
  change (Znth 1 [e0; link_entry; end_entry]) with link_entry;
  change (Znth 2 [e0; link_entry; end_entry]) with end_entry;
  unfold link_entry, end_entry; cbv beta iota.
(* Say what a temporary holds, in a plainer form. *)
Ltac holds x v tac :=
  match goal with
  | |- context [temp x ?w] => replace w with v by tac
  end.

(** ** The proof *)

(* The end of the function, from the store of the input left: the output
   left is as it was, the bits and the bit count are stored, and the
   function returns. *)
Ltac output_and_return m outp :=
  step;
  branch; [ ordered | | ];
  [ match goal with
    | H : typed_true _ _ |- _ =>
        apply (order_true0 m) in H; [ | assumption | lia ]
    end;
    forward; [ diff_defined | ];
    as_diff;
    rewrite (ptr_diff0 m outp (m - 257)), add_left by (auto; rep_lia);
    replace (257 + (m - 257)) with m by lia;
    step; step; step; forward;
    entailer!;
    rewrite !Int64.Z_mod_modulus_eq, !Z.mod_small by rep_lia;
    cancel
  | match goal with
    | H : typed_false _ _ |- _ =>
        apply (order_false0 m) in H; [ lia | assumption | lia ]
    end ].

Lemma body_inflate_fast_link :
  semax_body Vprog [] f_inflate_fast_loops inflate_fast_link_spec.
Proof.
  start_function.
  repeat step.
  assert_PROP (isptr inp /\ isptr outp /\ isptr lcode) as PTR by entailer!.
  destruct PTR as (Pin & Pout & Pcode).
  assert_PROP (field_compatible (tarray tcode 3) [] lcode) as Ftab by entailer!.
  assert_PROP (field_compatible (tarray tuchar n) [] inp) as Fin by entailer!.
  assert_PROP (field_compatible (tarray tuchar m) [] outp) as Fout by entailer!.
  rewrite (byte_far inp n 5), (byte_far outp m 257) by (auto; lia).
  (* what the loops do not touch is put aside *)
  freeze FR := - (field_at _ _ [StructField _mode] _ _)
                 (data_at shc _ _ _) (data_at shi _ _ _).
  (* the loop of the function: its body is passed once, and left by a break *)
  match goal with
  | |- semax _ ?P (Ssequence (Sloop _ _) _) _ =>
      forward_loop P continue: (PROP (False) LOCAL () SEP ())
        break:
        (PROP ()
         LOCAL (temp _hold (Vlong (Int64.repr 0)); temp _bits (Vint (Int.repr 14));
                temp _in (offset_val 2 inp); temp _last (offset_val (n - 5) inp);
                temp _out outp; temp _end (offset_val (m - 257) outp);
                temp _state state; temp _strm strm)
         SEP (FRZL FR;
              field_at shs tstate [StructField _mode] (Vint (Int.repr 16191)) state;
              data_at shc (tarray tcode 3) [e0; link_entry; end_entry] lcode;
              data_at shi (tarray tuchar n)
                      (Vint (Int.repr 1) :: Vint (Int.repr 0) :: rest) inp))
  end.
  - entailer!.
  - (* two bytes are read *)
    apply semax_if_seq. forward_if; [ | lia ].
    assert_PROP (inp = field_address (tarray tuchar n) [ArraySubsc 0] inp) as A0.
    { entailer!. rewrite field_address_offset by auto with field_compatible.
      simpl. rewrite isptr_offset_val_zero; auto. }
    assert_PROP (offset_val 1 inp
                 = field_address (tarray tuchar n) [ArraySubsc 1] inp) as A1.
    { entailer!. rewrite field_address_offset by auto with field_compatible.
      reflexivity. }
    step. step. step. step. step. step. step.
    rewrite (byte_next inp) by assumption.
    rewrite (byte_next (offset_val 1 inp))
      by (apply isptr_offset_val'; assumption).
    rewrite offset_offset_val. change (1 + 1) with 2.
    step. step. step.
    (* the entry of the table that the first bit chooses *)
    step. step.
    holds _here (offset_val 4 lcode) ltac:(clear - Pcode; closed_from lcode).
    holds _hold (Vlong (Int64.repr 1)) ltac:(closed).
    holds _bits (Vint (Int.repr 16)) ltac:(closed).
    (* where the fields of the two entries are *)
    assert (Eop1 : offset_val 0 (offset_val 4 lcode)
                   = field_address (tarray tcode 3)
                       [StructField _op; ArraySubsc 1] lcode).
    { rewrite field_address_offset by auto with field_compatible.
      rewrite offset_offset_val. reflexivity. }
    assert (Ebits1 : offset_val 1 (offset_val 4 lcode)
                     = field_address (tarray tcode 3)
                         [StructField _bits; ArraySubsc 1] lcode).
    { rewrite field_address_offset by auto with field_compatible.
      rewrite offset_offset_val. reflexivity. }
    assert (Eval1 : offset_val 2 (offset_val 4 lcode)
                    = field_address (tarray tcode 3)
                        [StructField _val; ArraySubsc 1] lcode).
    { rewrite field_address_offset by auto with field_compatible.
      rewrite offset_offset_val. reflexivity. }
    assert (Eop2 : offset_val 0 (offset_val 8 lcode)
                   = field_address (tarray tcode 3)
                       [StructField _op; ArraySubsc 2] lcode).
    { rewrite field_address_offset by auto with field_compatible.
      rewrite offset_offset_val. reflexivity. }
    assert (Ebits2 : offset_val 1 (offset_val 8 lcode)
                     = field_address (tarray tcode 3)
                         [StructField _bits; ArraySubsc 2] lcode).
    { rewrite field_address_offset by auto with field_compatible.
      rewrite offset_offset_val. reflexivity. }
    (* the loop made at dolen: round it once by the continue that was a
       jump, and out of it by a flagged break *)
    forward_loop
      (EX second : bool,
       PROP ()
       LOCAL (temp _here (offset_val (if second then 8 else 4) lcode);
              temp _hold (Vlong (Int64.repr (if second then 0 else 1)));
              temp _bits (Vint (Int.repr (if second then 15 else 16)));
              temp _leave_len (Vint (Int.repr 0)); temp _lcode lcode;
              temp _in (offset_val 2 inp); temp _last (offset_val (n - 5) inp);
              temp _out outp; temp _end (offset_val (m - 257) outp);
              temp _state state; temp _strm strm)
       SEP (FRZL FR;
            field_at shs tstate [StructField _mode] (Vint (Int.repr mode)) state;
            data_at shc (tarray tcode 3) [e0; link_entry; end_entry] lcode;
            data_at shi (tarray tuchar n)
                    (Vint (Int.repr 1) :: Vint (Int.repr 0) :: rest) inp))%assert
      break:
      (PROP ()
       LOCAL (temp _leave_len (Vint (Int.repr 1));
              temp _hold (Vlong (Int64.repr 0)); temp _bits (Vint (Int.repr 14));
              temp _in (offset_val 2 inp); temp _last (offset_val (n - 5) inp);
              temp _out outp; temp _end (offset_val (m - 257) outp);
              temp _state state; temp _strm strm)
       SEP (FRZL FR;
            field_at shs tstate [StructField _mode] (Vint (Int.repr 16191)) state;
            data_at shc (tarray tcode 3) [e0; link_entry; end_entry] lcode;
            data_at shi (tarray tuchar n)
                    (Vint (Int.repr 1) :: Vint (Int.repr 0) :: rest) inp)).
    + Exists false. entailer!.
    + Intros second. destruct second.
      * (* the second round: the entry is the end of the block *)
        step. step. step. step. step. step. entries e0.
        branch; [ absurd | ].
        branch; [ absurd | ].
        branch; [ absurd | ].
        branch; [ | absurd ].
        step. step.
        holds _hold (Vlong (Int64.repr 0)) ltac:(closed).
        holds _bits (Vint (Int.repr 14)) ltac:(closed).
        forward. unfold link_entry, end_entry. entailer!.
      * (* the first round: the entry is a link *)
        step. step. step. step. step. step.
        branch; [ lia | ].
        branch; [ absurd | ].
        branch; [ | absurd ].
        step. step. entries e0.
        holds _here (offset_val 8 lcode) ltac:(clear - Pcode; closed_from lcode).
        holds _hold (Vlong (Int64.repr 0)) ltac:(closed).
        holds _bits (Vint (Int.repr 15)) ltac:(closed).
        forward. Exists true. unfold link_entry, end_entry. entailer!.
    + (* the flag is set: the loop of the function is left *)
      forward_if; [ | absurd ].
      forward. entailer!.
  - (* after the loop: unused bits are handed back, and the state is stored *)
    thaw FR.
    step. step. step. step.
    holds _hold (Vlong (Int64.repr 0)) ltac:(closed).
    holds _bits (Vint (Int.repr 6)) ltac:(closed).
    holds _in (offset_val 1 inp)
      ltac:(clear - Pin; destruct inp; try contradiction; simpl;
            rewrite Ptrofs.sub_add_opp, Ptrofs.add_assoc; f_equal; f_equal;
            closed).
    step. step.
    (* how much input is left: one byte fewer, on either side of the test *)
    branch; [ ordered | | ].
    + match goal with
      | H : typed_true _ _ |- _ =>
          apply (order_true n) in H; [ | assumption | lia | lia ]
      end.
      forward; [ diff_defined | ].
      as_diff. rewrite (ptr_diff n inp 1 (n - 5)), add_left by (auto; rep_lia).
      replace (5 + (n - 5 - 1)) with (n - 1) by lia.
      output_and_return m outp.
    + match goal with
      | H : typed_false _ _ |- _ =>
          apply (order_false n) in H; [ | assumption | lia | lia ]
      end.
      forward; [ diff_defined | ].
      as_diff. rewrite (ptr_diff n inp (n - 5) 1), sub_left by (auto; rep_lia).
      replace (5 - (1 - (n - 5))) with (n - 1) by lia.
      output_and_return m outp.
Qed.
