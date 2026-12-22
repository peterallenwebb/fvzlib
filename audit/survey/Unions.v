(** * zlib's unions, read by either member

    zlib has two unions, both in an entry of a tree of the compressor:
    a count or a code, and a parent or a length.  Each has two members
    of the same type.  VST writes the value of a union with the member
    it was stored by, and gives the other member no value.  The rule
    here says that for these unions the two ways of writing a value
    describe the same memory.  So a proof may take an entry that was
    written by one member as written by the other, and read it. *)

Require Import VST.floyd.proofauto.
Require Import trees_clight.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.

(** An entry of a tree, as zlib declares it. *)
Definition tentry := Tstruct _ct_data_s noattr.

(** The number a union holds, by whichever member. *)
Definition held (u : val + val) : val :=
  match u with inl v | inr v => v end.

(** Two entries that hold the same two numbers. *)
Definition alike (a b : (val + val) * (val + val)) : Prop :=
  held (fst a) = held (fst b) /\ held (snd a) = held (snd b).

Lemma alike_same : forall a, alike a a.
Proof. intros; split; reflexivity. Qed.

Lemma entry_by_either_member : forall sh (a b : (val + val) * (val + val)),
  alike a b -> data_at_rec sh tentry a = data_at_rec sh tentry b.
Proof.
  intros sh [[a1 | a1] [a2 | a2]] [[b1 | b1] [b2 | b2]] [E1 E2];
    simpl in E1, E2; subst; reflexivity.
Qed.

(** A tree whose entries are alike, one by one, is the same memory. *)
Theorem tree_by_either_member :
  forall sh n (l l' : list (reptype tentry)) p,
  Zlength l = Zlength l' ->
  (forall i, alike (Znth i l) (Znth i l')) ->
  data_at sh (tarray tentry n) l p = data_at sh (tarray tentry n) l' p.
Proof.
  intros sh n l l' p LEN ALIKE.
  unfold data_at, field_at. f_equal.
  unfold at_offset.
  rewrite !data_at_rec_eq.
  simpl.
  assert (forall x : list (reptype tentry),
            @unfold_reptype _ (tarray tentry n) x = x) as UNF
    by (intro; apply JMeq_eq; apply (unfold_reptype_JMeq (tarray tentry n))).
  rewrite !UNF.
  apply array_pred_ext; [ exact LEN | ].
  intros i I.
  unfold at_offset.
  rewrite (entry_by_either_member sh _ _ (ALIKE (i - 0))).
  reflexivity.
Qed.

(** One entry of a tree changed to one that is alike. *)
Lemma alike_upd : forall (l : list (reptype tentry)) k a b,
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
