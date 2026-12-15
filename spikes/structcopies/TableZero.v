(** * A contract for [inflate_table], with its copies split

    The function is the one [SplitMade.v] makes from what clightgen
    gives: [inflate_table] of [inftrees.c], with each of its four
    structure copies split into loads and stores of the fields.

    The contract covers one kind of call: every code length is zero.
    Then no length is in use, and the function makes a table of two
    entries that make decoding report an error, sets the root to one
    bit, and returns 0.  The proof goes through the three loops that
    lead there, and through two of the four split copies.

    The contract is ours, and no one has read it.  That the split keeps
    the behaviour of the function is not proven. *)

Require Import VST.floyd.proofauto.
Require Import Split SplitMade.
Require Import inftrees_clight.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Abbreviation tcode := (Tstruct __1195 noattr).

(** The entry that makes decoding report an error: an operation of 64,
    one bit, and no value. *)
Definition bad_entry : reptype tcode :=
  (Vint (Int.repr 64), (Vint (Int.repr 1), Vint (Int.repr 0))).

Abbreviation zeros n := (Zrepeat (Vint (Int.repr 0)) n).

Definition inflate_table_zero_spec : ident * funspec :=
 DECLARE _inflate_table
  WITH type : Z, lens : val, shl : share, n : Z, table : val, sht : share,
       tab : val, shc : share, bits : val, shb : share, root : Z, work : val
  PRE [ tint, tptr tushort, tuint, tptr (tptr tcode), tptr tuint,
        tptr tushort ]
    PROP (readable_share shl; writable_share sht; writable_share shc;
          writable_share shb; 0 <= n <= Int.max_unsigned;
          0 <= root <= Int.max_unsigned)
    PARAMS (Vint (Int.repr type); lens; Vint (Int.repr n); table; bits; work)
    SEP (data_at shl (tarray tushort n) (zeros n) lens;
         data_at sht (tptr tcode) tab table;
         data_at_ shc (tarray tcode 2) tab;
         data_at shb tuint (Vint (Int.repr root)) bits)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 0))
    SEP (data_at shl (tarray tushort n) (zeros n) lens;
         data_at sht (tptr tcode) (offset_val 8 tab) table;
         data_at shc (tarray tcode 2) [bad_entry; bad_entry] tab;
         data_at shb tuint (Vint (Int.repr 1)) bits).

(* The three constants that are stored into [here], as C casts them. *)
Lemma cast_64 : Int.zero_ext 8 (Int.zero_ext 8 (Int.repr 64)) = Int.repr 64.
Proof. apply Int.same_if_eq. vm_compute. reflexivity. Qed.
Lemma cast_1 : Int.zero_ext 8 (Int.zero_ext 8 (Int.repr 1)) = Int.repr 1.
Proof. apply Int.same_if_eq. vm_compute. reflexivity. Qed.
Lemma cast_0 : Int.zero_ext 16 (Int.zero_ext 16 (Int.repr 0)) = Int.repr 0.
Proof. apply Int.same_if_eq. vm_compute. reflexivity. Qed.

(* The same, as a field of [here] is loaded and stored again. *)
Lemma ext_64 : Int.zero_ext 8 (Int.repr 64) = Int.repr 64.
Proof. apply Int.same_if_eq. vm_compute. reflexivity. Qed.
Lemma ext_1 : Int.zero_ext 8 (Int.repr 1) = Int.repr 1.
Proof. apply Int.same_if_eq. vm_compute. reflexivity. Qed.
Lemma ext_0 : Int.zero_ext 16 (Int.repr 0) = Int.repr 0.
Proof. apply Int.same_if_eq. vm_compute. reflexivity. Qed.

(* What a table is after stores into the fields of its entries. *)
Ltac tidy_table :=
  rewrite ?ext_64, ?ext_1, ?ext_0;
  repeat first [ rewrite upd_Znth0 | rewrite Znth_0_cons
               | rewrite upd_Znth_cons by lia
               | rewrite Znth_pos_cons by lia
               | progress change (1 - 1) with 0
               | progress cbn [fst snd] ].

(* A pointer to an entry, moved on by one entry. *)
Ltac next_entry :=
  rewrite sem_add_pi'
    by first [reflexivity | assumption | solve [auto] | rep_lia];
  change (sizeof (Tstruct __1195 noattr) * 1) with 4.

(* A load from a list that is a count and then zeros, or all zeros. *)
Ltac simplify_Znth :=
  rewrite ?Znth_0_cons; rewrite ?Znth_pos_cons by lia;
  rewrite ?Znth_Zrepeat by lia.
Ltac load :=
  forward; simplify_Znth;
  try solve [entailer!; simplify_Znth; simpl;
             rewrite ?Int.unsigned_repr by rep_lia; rep_lia].

Lemma body_inflate_table_zero :
  semax_body Vprog [] f_inflate_table_split inflate_table_zero_spec.
Proof.
  start_function.
  forward. forward. forward.
  (* count[len] = 0, for each length *)
  rewrite (data_at__eq Tsh (tarray tushort 16) v_count).
  change (default_val (tarray tushort 16)) with (Zrepeat Vundef 16).
  forward_loop
    (EX i : Z,
     PROP (0 <= i <= 16)
     LOCAL (temp _len (Vint (Int.repr i));
            lvar _offs (tarray tushort 16) v_offs;
            lvar _count (tarray tushort 16) v_count;
            lvar _here (Tstruct __1195 noattr) v_here;
            temp _type (Vint (Int.repr type)); temp _lens lens;
            temp _codes (Vint (Int.repr n)); temp _table table;
            temp _bits bits; temp _work work)
     SEP (data_at_ Tsh (tarray tushort 16) v_offs;
          data_at Tsh (tarray tushort 16) (zeros i ++ Zrepeat Vundef (16 - i))
                  v_count;
          data_at_ Tsh (Tstruct __1195 noattr) v_here;
          data_at shl (tarray tushort n) (zeros n) lens;
          data_at sht (tptr tcode) tab table; data_at_ shc (tarray tcode 2) tab;
          data_at shb tuint (Vint (Int.repr root)) bits))
    break:
    (PROP ()
     LOCAL (lvar _offs (tarray tushort 16) v_offs;
            lvar _count (tarray tushort 16) v_count;
            lvar _here (Tstruct __1195 noattr) v_here;
            temp _type (Vint (Int.repr type)); temp _lens lens;
            temp _codes (Vint (Int.repr n)); temp _table table;
            temp _bits bits; temp _work work)
     SEP (data_at_ Tsh (tarray tushort 16) v_offs;
          data_at Tsh (tarray tushort 16) (zeros 16) v_count;
          data_at_ Tsh (Tstruct __1195 noattr) v_here;
          data_at shl (tarray tushort n) (zeros n) lens;
          data_at sht (tptr tcode) tab table; data_at_ shc (tarray tcode 2) tab;
          data_at shb tuint (Vint (Int.repr root)) bits)).
  - forward. Exists 0. entailer!.
  - Intros i.
    forward_if.
    + forward. forward. Exists (i + 1). entailer!.
      all: try (apply derives_refl'; f_equal; list_solve).
    + forward. entailer!.
      all: try (assert (i = 16) by lia; subst i;
                apply derives_refl'; f_equal; list_solve).
  - (* count[lens[sym]]++, for each symbol: every length is zero *)
    forward_loop
      (EX i : Z, EX c : Z,
       PROP (0 <= i <= n; 0 <= c <= 65535)
       LOCAL (temp _sym (Vint (Int.repr i));
              lvar _offs (tarray tushort 16) v_offs;
              lvar _count (tarray tushort 16) v_count;
              lvar _here (Tstruct __1195 noattr) v_here;
              temp _type (Vint (Int.repr type)); temp _lens lens;
              temp _codes (Vint (Int.repr n)); temp _table table;
              temp _bits bits; temp _work work)
       SEP (data_at_ Tsh (tarray tushort 16) v_offs;
            data_at Tsh (tarray tushort 16) (Vint (Int.repr c) :: zeros 15)
                    v_count;
            data_at_ Tsh (Tstruct __1195 noattr) v_here;
            data_at shl (tarray tushort n) (zeros n) lens;
            data_at sht (tptr tcode) tab table;
            data_at_ shc (tarray tcode 2) tab;
            data_at shb tuint (Vint (Int.repr root)) bits))
      break:
      (EX c : Z,
       PROP (0 <= c <= 65535)
       LOCAL (lvar _offs (tarray tushort 16) v_offs;
              lvar _count (tarray tushort 16) v_count;
              lvar _here (Tstruct __1195 noattr) v_here;
              temp _type (Vint (Int.repr type)); temp _lens lens;
              temp _codes (Vint (Int.repr n)); temp _table table;
              temp _bits bits; temp _work work)
       SEP (data_at_ Tsh (tarray tushort 16) v_offs;
            data_at Tsh (tarray tushort 16) (Vint (Int.repr c) :: zeros 15)
                    v_count;
            data_at_ Tsh (Tstruct __1195 noattr) v_here;
            data_at shl (tarray tushort n) (zeros n) lens;
            data_at sht (tptr tcode) tab table;
            data_at_ shc (tarray tcode 2) tab;
            data_at shb tuint (Vint (Int.repr root)) bits)).
    + forward. Exists 0 0. entailer!.
    + Intros i c.
      forward_if.
      * load. load. load.
        forward. forward.
        rewrite upd_Znth0.
        match goal with |- context [Int.zero_ext 16 ?y] =>
          pose proof (Int.zero_ext_range 16 y ltac:(compute; split; congruence))
            as Hrange;
          change (two_p 16) with 65536 in Hrange;
          Exists (i + 1) (Int.unsigned (Int.zero_ext 16 y))
        end.
        rewrite Int.repr_unsigned. entailer!.
      * forward. Exists c. entailer!.
    + (* the longest length in use: there is none *)
      Intros c.
      forward.
      forward_loop
        (EX m : Z,
         PROP (0 <= m <= 15)
         LOCAL (temp _max (Vint (Int.repr m));
                temp _root (Vint (Int.repr root));
                lvar _offs (tarray tushort 16) v_offs;
                lvar _count (tarray tushort 16) v_count;
                lvar _here (Tstruct __1195 noattr) v_here;
                temp _type (Vint (Int.repr type)); temp _lens lens;
                temp _codes (Vint (Int.repr n)); temp _table table;
                temp _bits bits; temp _work work)
         SEP (data_at_ Tsh (tarray tushort 16) v_offs;
              data_at Tsh (tarray tushort 16) (Vint (Int.repr c) :: zeros 15)
                      v_count;
              data_at_ Tsh (Tstruct __1195 noattr) v_here;
              data_at shl (tarray tushort n) (zeros n) lens;
              data_at sht (tptr tcode) tab table;
              data_at_ shc (tarray tcode 2) tab;
              data_at shb tuint (Vint (Int.repr root)) bits))
        continue:
        (EX m : Z,
         PROP (1 <= m <= 15)
         LOCAL (temp _max (Vint (Int.repr m));
                temp _root (Vint (Int.repr root));
                lvar _offs (tarray tushort 16) v_offs;
                lvar _count (tarray tushort 16) v_count;
                lvar _here (Tstruct __1195 noattr) v_here;
                temp _type (Vint (Int.repr type)); temp _lens lens;
                temp _codes (Vint (Int.repr n)); temp _table table;
                temp _bits bits; temp _work work)
         SEP (data_at_ Tsh (tarray tushort 16) v_offs;
              data_at Tsh (tarray tushort 16) (Vint (Int.repr c) :: zeros 15)
                      v_count;
              data_at_ Tsh (Tstruct __1195 noattr) v_here;
              data_at shl (tarray tushort n) (zeros n) lens;
              data_at sht (tptr tcode) tab table;
              data_at_ shc (tarray tcode 2) tab;
              data_at shb tuint (Vint (Int.repr root)) bits))
        break:
        (PROP ()
         LOCAL (temp _max (Vint (Int.repr 0));
                temp _root (Vint (Int.repr root));
                lvar _offs (tarray tushort 16) v_offs;
                lvar _count (tarray tushort 16) v_count;
                lvar _here (Tstruct __1195 noattr) v_here;
                temp _type (Vint (Int.repr type)); temp _lens lens;
                temp _codes (Vint (Int.repr n)); temp _table table;
                temp _bits bits; temp _work work)
         SEP (data_at_ Tsh (tarray tushort 16) v_offs;
              data_at Tsh (tarray tushort 16) (Vint (Int.repr c) :: zeros 15)
                      v_count;
              data_at_ Tsh (Tstruct __1195 noattr) v_here;
              data_at shl (tarray tushort n) (zeros n) lens;
              data_at sht (tptr tcode) tab table;
              data_at_ shc (tarray tcode 2) tab;
              data_at shb tuint (Vint (Int.repr root)) bits)).
      * forward. Exists 15. entailer!.
      * Intros m.
        forward_if.
        -- load.
           forward_if.
           ++ discriminate.
           ++ forward. Exists m. entailer!.
        -- forward. assert (m = 0) by lia. subst m. entailer!.
      * Intros m. forward. Exists (m - 1). entailer!.
      * (* if (root > max) root = max *)
        forward_if
          (EX r : Z,
           PROP ()
           LOCAL (temp _max (Vint (Int.repr 0));
                  temp _root (Vint (Int.repr r));
                  lvar _offs (tarray tushort 16) v_offs;
                lvar _count (tarray tushort 16) v_count;
                lvar _here (Tstruct __1195 noattr) v_here;
                temp _type (Vint (Int.repr type)); temp _lens lens;
                temp _codes (Vint (Int.repr n)); temp _table table;
                temp _bits bits; temp _work work)
           SEP (data_at_ Tsh (tarray tushort 16) v_offs;
              data_at Tsh (tarray tushort 16) (Vint (Int.repr c) :: zeros 15)
                      v_count;
              data_at_ Tsh (Tstruct __1195 noattr) v_here;
              data_at shl (tarray tushort n) (zeros n) lens;
              data_at sht (tptr tcode) tab table;
              data_at_ shc (tarray tcode 2) tab;
              data_at shb tuint (Vint (Int.repr root)) bits)).
        -- forward. Exists 0. entailer!.
        -- forward. Exists root. entailer!.
        -- Intros r.
           (* if (max == 0): it is *)
           forward_if (PROP (False) LOCAL () SEP ()).
           ++ forward. forward. forward.
              rewrite cast_64, cast_1, cast_0.
              assert_PROP (isptr tab) as Ptab by entailer!.
              assert_PROP (field_compatible (tarray tcode 2) [] tab) as FC
                by entailer!.
              (* where the fields of the two entries are *)
              assert (Eop0 : offset_val 0 tab
                             = field_address (tarray tcode 2)
                                 [StructField _op; ArraySubsc 0] tab).
              { rewrite field_address_offset by auto with field_compatible.
                reflexivity. }
              assert (Ebits0 : offset_val 1 tab
                               = field_address (tarray tcode 2)
                                   [StructField _bits; ArraySubsc 0] tab).
              { rewrite field_address_offset by auto with field_compatible.
                reflexivity. }
              assert (Eval0 : offset_val 2 tab
                              = field_address (tarray tcode 2)
                                  [StructField _val; ArraySubsc 0] tab).
              { rewrite field_address_offset by auto with field_compatible.
                reflexivity. }
              assert (Eop1 : offset_val 0 (offset_val 4 tab)
                             = field_address (tarray tcode 2)
                                 [StructField _op; ArraySubsc 1] tab).
              { rewrite field_address_offset by auto with field_compatible.
                rewrite offset_offset_val. reflexivity. }
              assert (Ebits1 : offset_val 1 (offset_val 4 tab)
                               = field_address (tarray tcode 2)
                                   [StructField _bits; ArraySubsc 1] tab).
              { rewrite field_address_offset by auto with field_compatible.
                rewrite offset_offset_val. reflexivity. }
              assert (Eval1 : offset_val 2 (offset_val 4 tab)
                              = field_address (tarray tcode 2)
                                  [StructField _val; ArraySubsc 1] tab).
              { rewrite field_address_offset by auto with field_compatible.
                rewrite offset_offset_val. reflexivity. }
              rewrite (data_at__eq shc (tarray tcode 2) tab).
              change (default_val (tarray tcode 2))
                with ([(Vundef, (Vundef, Vundef)); (Vundef, (Vundef, Vundef))]
                      : list (val * (val * val))).
              (* the entry is copied to the table, the first time *)
              forward. forward. next_entry.
              forward. forward. forward.
              forward. forward. forward.
              tidy_table.
              (* and the second time *)
              forward. forward. next_entry.
              rewrite offset_offset_val. change (4 + 4) with 8.
              forward. forward. forward.
              forward. forward. forward.
              tidy_table.
              (* the root is set to 1, and 0 is returned *)
              forward.
              forward.
              unfold bad_entry. entailer!.
           ++ (* the rest of the function is not reached *)
              Intros. contradiction.
Qed.
