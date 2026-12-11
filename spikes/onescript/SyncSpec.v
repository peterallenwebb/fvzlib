(** * [syncsearch]: the function with ticks, and the two contracts *)

Require Import VST.floyd.proofauto.
From fvzlib.proofs.lib Require Import Ticks TickLogic.
Require Import inflate_clight SyncModel.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

(** The counter is the one global variable that the function with ticks
    uses. *)
Definition Vprog_ticks : varspecs := [(_fvz_ticks, tulong)].

(** The function with a tick on entry and at the start of every loop
    iteration, computed by [instrument_function]. *)
Definition f_syncsearch_ticked : function :=
  ltac:(let r := eval cbv beta iota delta
                   [instrument_function add_ticks tick f_syncsearch
                    fn_return fn_callconv fn_params fn_vars fn_temps fn_body]
                 in (instrument_function f_syncsearch) in
        exact r).

Example ticked_syncsearch :
  f_syncsearch_ticked = instrument_function f_syncsearch.
Proof. reflexivity. Qed.
Example erase_syncsearch :
  erase_ticks (fn_body f_syncsearch_ticked) = fn_body f_syncsearch.
Proof. reflexivity. Qed.

Definition bytes_of (bs : list byte) : list Z := map Byte.unsigned bs.

(** One tick on entry, and one at each test of the loop's condition:
    once for each byte read, and once more for the test that ends it. *)
Definition syncsearch_cost (len : Z) : Z := len + 2.

Definition syncsearch_spec : ident * funspec :=
 DECLARE _syncsearch
  WITH have : val, shh : share, got : Z, sh : share, bs : list byte, buf : val
  PRE [ tptr tuint, tptr tuchar, tuint ]
    PROP (writable_share shh; 0 <= got <= Int.max_unsigned;
          readable_share sh; Zlength bs <= Int.max_unsigned)
    PARAMS (have; buf; Vint (Int.repr (Zlength bs)))
    SEP (data_at shh tuint (Vint (Int.repr got)) have;
         data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf)
  POST [ tuint ]
    PROP ()
    RETURN (Vint (Int.repr (sync_read got (bytes_of bs))))
    SEP (data_at shh tuint (Vint (Int.repr (sync_have got (bytes_of bs)))) have;
         data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf).

Definition syncsearch_ticked_spec : ident * funspec :=
 DECLARE _syncsearch
  WITH have : val, shh : share, got : Z, sh : share, bs : list byte, buf : val,
       gv : globals, t : Z
  PRE [ tptr tuint, tptr tuchar, tuint ]
    PROP (writable_share shh; 0 <= got <= Int.max_unsigned;
          readable_share sh; Zlength bs <= Int.max_unsigned;
          syncsearch_cost (Zlength bs) <= t <= Int64.max_unsigned)
    PARAMS (have; buf; Vint (Int.repr (Zlength bs)))
    GLOBALS (gv)
    SEP (data_at shh tuint (Vint (Int.repr got)) have;
         data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf;
         ticks gv t)
  POST [ tuint ]
    EX used : Z,
    PROP (0 <= used <= syncsearch_cost (Zlength bs))
    RETURN (Vint (Int.repr (sync_read got (bytes_of bs))))
    SEP (data_at shh tuint (Vint (Int.repr (sync_have got (bytes_of bs)))) have;
         data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf;
         ticks gv (t - used)).

(** ** The model, by position in the buffer *)

Lemma Zlength_bytes_of bs : Zlength (bytes_of bs) = Zlength bs.
Proof. unfold bytes_of. apply Zlength_map. Qed.

(** What is left of the buffer from position [i]. *)
Definition rest_from (i : Z) (bs : list byte) : list Z :=
  sublist i (Zlength bs) (bytes_of bs).

(** Reading one more byte, at position [i]. *)
Lemma sync_run_next got bs i :
  0 <= i < Zlength bs -> got < 4 ->
  let g := sync_step got (Byte.unsigned (Znth i bs)) in
  sync_run got (rest_from i bs)
  = (sync_have g (rest_from (i + 1) bs), sync_read g (rest_from (i + 1) bs) + 1).
Proof.
  intros. unfold rest_from.
  rewrite (sublist_next i) by (rewrite ?Zlength_bytes_of; lia).
  rewrite sync_run_cons by lia.
  unfold bytes_of. rewrite Znth_map by lia. reflexivity.
Qed.

Lemma rest_from_end bs : rest_from (Zlength bs) bs = [].
Proof. unfold rest_from. apply sublist_nil. Qed.

Lemma rest_from_start bs : rest_from 0 bs = bytes_of bs.
Proof.
  unfold rest_from. rewrite <- Zlength_bytes_of.
  apply sublist_same; reflexivity.
Qed.

(** ** The loop's invariant

    With [i] bytes read and the count at [g], the answer for the whole
    buffer is the answer for what is left of it, and [i] more bytes
    read. *)
Definition sync_at (got : Z) (bs : list byte) (i g : Z) : Prop :=
  sync_run got (bytes_of bs)
  = (sync_have g (rest_from i bs), sync_read g (rest_from i bs) + i).

Lemma sync_at_start got bs : sync_at got bs 0 got.
Proof.
  unfold sync_at. rewrite rest_from_start, Z.add_0_r.
  unfold sync_have, sync_read.
  destruct (sync_run got (bytes_of bs)). reflexivity.
Qed.

Lemma sync_at_next got bs i g :
  sync_at got bs i g -> 0 <= i < Zlength bs -> g < 4 ->
  sync_at got bs (i + 1) (sync_step g (Byte.unsigned (Znth i bs))).
Proof.
  unfold sync_at. intros E Hi Hg. rewrite E.
  unfold sync_have at 1, sync_read at 1.
  rewrite sync_run_next by lia. simpl. f_equal. lia.
Qed.

(** The loop ends when the buffer does, or with the count at 4 or more. *)
Lemma sync_at_stop got bs i g :
  sync_at got bs i g -> i <= Zlength bs -> Zlength bs <= i \/ 4 <= g ->
  sync_have got (bytes_of bs) = g /\ sync_read got (bytes_of bs) = i.
Proof.
  unfold sync_at. intros E Hi Hstop.
  unfold sync_have at 1, sync_read at 1. rewrite E. simpl.
  destruct Hstop as [Hend | Hfour].
  - assert (i = Zlength bs) by lia. subst i. rewrite rest_from_end.
    unfold sync_have, sync_read. simpl. lia.
  - rewrite sync_have_done, sync_read_done by lia. lia.
Qed.

(** ** The three ways a byte moves the count *)

Lemma sync_step_match g b :
  b = (if g <? 2 then 0 else 255) -> sync_step g b = g + 1.
Proof. intros ->. unfold sync_step. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma sync_step_other g b :
  b <> (if g <? 2 then 0 else 255) -> b <> 0 -> sync_step g b = 0.
Proof.
  intros H1 H2. unfold sync_step.
  apply Z.eqb_neq in H1, H2. rewrite H1, H2. reflexivity.
Qed.

Lemma sync_step_zero g b :
  b <> (if g <? 2 then 0 else 255) -> b = 0 -> sync_step g b = 4 - g.
Proof.
  intros H1 ->. unfold sync_step.
  apply Z.eqb_neq in H1. rewrite H1. reflexivity.
Qed.

(** ** The loop's test

    [next < len && got < 4] is computed in two steps, into a temporary. *)

Lemma test_both i n g :
  i < n -> Val.of_bool ((i <? n) && (g <? 4))%bool = bool2val (zlt g 4).
Proof.
  intros. rewrite (proj2 (Z.ltb_lt i n)) by lia. simpl.
  destruct (zlt g 4); simpl.
  - rewrite (proj2 (Z.ltb_lt g 4)) by lia. reflexivity.
  - rewrite (proj2 (Z.ltb_ge g 4)) by lia. reflexivity.
Qed.

Lemma test_first_fails i n g :
  n <= i -> Val.of_bool ((i <? n) && (g <? 4))%bool = Vint (Int.repr 0).
Proof. intros. rewrite (proj2 (Z.ltb_ge i n)) by lia. reflexivity. Qed.

Lemma test_true i n g :
  typed_true tint (if ((i <? n) && (g <? 4))%bool then Vtrue else Vfalse) ->
  i < n /\ g < 4.
Proof.
  destruct ((i <? n) && (g <? 4))%bool eqn:E; intros H.
  - apply andb_prop in E. destruct E. split; apply Z.ltb_lt; assumption.
  - inversion H.
Qed.

Lemma test_false i n g :
  typed_false tint (if ((i <? n) && (g <? 4))%bool then Vtrue else Vfalse) ->
  n <= i \/ 4 <= g.
Proof.
  destruct ((i <? n) && (g <? 4))%bool eqn:E; intros H.
  - inversion H.
  - apply andb_false_iff in E.
    destruct E as [E|E]; apply Z.ltb_ge in E; [left | right]; lia.
Qed.

(** ** A byte read from the buffer *)

Lemma tc_Vubyte b : tc_val tuchar (Vubyte b).
Proof.
  unfold Vubyte. simpl. pose proof (Byte.unsigned_range_2 b).
  rewrite Int.unsigned_repr by rep_lia. rep_lia.
Qed.

Lemma byte_matches g b :
  Int.repr (Byte.unsigned b) = Int.repr (if g <? 2 then 0 else 255) ->
  Byte.unsigned b = (if g <? 2 then 0 else 255).
Proof.
  intros H. pose proof (Byte.unsigned_range_2 b).
  apply repr_inj_unsigned in H; [assumption | rep_lia |].
  destruct (g <? 2); rep_lia.
Qed.

Lemma byte_differs g b :
  Int.repr (Byte.unsigned b) <> Int.repr (if g <? 2 then 0 else 255) ->
  Byte.unsigned b <> (if g <? 2 then 0 else 255).
Proof. intros H E. apply H. rewrite E. reflexivity. Qed.

Lemma byte_nonzero b : typed_true tuchar (Vubyte b) -> Byte.unsigned b <> 0.
Proof.
  unfold typed_true, Vubyte. simpl. intros H E. rewrite E in H.
  change (Int.repr 0) with Int.zero in H. rewrite Int.eq_true in H.
  discriminate H.
Qed.

Lemma byte_zero b : typed_false tuchar (Vubyte b) -> Byte.unsigned b = 0.
Proof.
  unfold typed_false, Vubyte. simpl. intros H.
  pose proof (Int.eq_spec (Int.repr (Byte.unsigned b)) Int.zero) as S.
  destruct (Int.eq (Int.repr (Byte.unsigned b)) Int.zero); [| discriminate H].
  pose proof (Byte.unsigned_range_2 b).
  change Int.zero with (Int.repr 0) in S.
  apply repr_inj_unsigned in S; rep_lia.
Qed.
