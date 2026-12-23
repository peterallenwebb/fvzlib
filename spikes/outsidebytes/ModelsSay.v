(** * What the four models say, read back

    Each model is a relation written with CompCert's operations on
    memory.  These lemmas say what a result of each model is like, in
    terms of what can afterwards be read, so that a reader can check a
    model against what the C function is known to do.

    They are consequences.  Nothing else in the spike uses them. *)
Require Import VST.floyd.proofauto.
Require Import compcert.common.Events.
Require Import SizedModel MemsetModel MemcpyModel.

(** [memcpy]: afterwards the bytes at the destination are the bytes
    that were at the source, the value is the destination, and nothing
    outside the destination's range has changed. *)
Lemma memcpy_says bp op bq oq n m v m' :
  model_memcpy [Vptr bp op; Vptr bq oq; Vlong n] m v m' ->
  v = Vptr bp op /\
  Mem.loadbytes m' bp (Ptrofs.unsigned op) (Int64.unsigned n)
  = Mem.loadbytes m bq (Ptrofs.unsigned oq) (Int64.unsigned n) /\
  Mem.unchanged_on
    (fun b o => ~ (b = bp /\ Ptrofs.unsigned op <= o
                   < Ptrofs.unsigned op + Int64.unsigned n)) m m'.
Proof.
  intros (bp' & op' & bq' & oq' & n' & bytes & E & D & L & S & ->).
  inversion E; subst bp' op' bq' oq' n'. clear E.
  pose proof (Mem.loadbytes_length _ _ _ _ _ L) as Len.
  pose proof (Int64.unsigned_range n) as Rn.
  split; [reflexivity |]. split.
  - rewrite L.
    replace (Int64.unsigned n) with (Z.of_nat (length bytes))
      by (rewrite Len; apply Z2Nat.id; lia).
    apply (Mem.loadbytes_storebytes_same _ _ _ _ _ S).
  - eapply Mem.storebytes_unchanged_on; [exact S |].
    intros i Hi N. apply N. split; [reflexivity |].
    rewrite Len, Z2Nat.id in Hi by lia. exact Hi.
Qed.

(** [memset]: afterwards the bytes at the destination are the byte,
    that many times, the value is the destination, and nothing outside
    the range has changed. *)
Lemma memset_says b ofs c n m v m' :
  model_memset [Vptr b ofs; Vint c; Vlong n] m v m' ->
  v = Vptr b ofs /\
  Mem.loadbytes m' b (Ptrofs.unsigned ofs) (Int64.unsigned n)
  = Some (repeat (Byte (Byte.repr (Int.unsigned c)))
            (Z.to_nat (Int64.unsigned n))) /\
  Mem.unchanged_on
    (fun b' o => ~ (b' = b /\ Ptrofs.unsigned ofs <= o
                    < Ptrofs.unsigned ofs + Int64.unsigned n)) m m'.
Proof.
  intros (b' & ofs' & c' & n' & E & S & ->).
  inversion E; subst b' ofs' c' n'. clear E.
  pose proof (Int64.unsigned_range n) as Rn.
  set (bytes := repeat (Byte (Byte.repr (Int.unsigned c)))
                  (Z.to_nat (Int64.unsigned n))) in *.
  assert (Len : Z.of_nat (length bytes) = Int64.unsigned n)
    by (unfold bytes; rewrite repeat_length, Z2Nat.id; lia).
  split; [reflexivity |]. split.
  - rewrite <- Len. apply (Mem.loadbytes_storebytes_same _ _ _ _ _ S).
  - eapply Mem.storebytes_unchanged_on; [exact S |].
    intros i Hi N. apply N. split; [reflexivity |]. lia.
Qed.

(** [zcalloc]: null and the same memory; or a pointer to the start of a
    block that was not there before, whose bytes from the start, as
    many as were asked for, can be freed, and so read and written; and
    no block that was there has changed. *)
Lemma zcalloc_says opaque i s m v m' :
  sized_zcalloc [opaque; Vint i; Vint s] m v m' ->
  (v = nullval /\ m' = m) \/
  exists b, v = Vptr b Ptrofs.zero /\
    ~ Mem.valid_block m b /\
    Mem.range_perm m' b 0 (Int.unsigned i * Int.unsigned s) Cur Freeable /\
    Mem.unchanged_on (fun b' _ => Mem.valid_block m b') m m'.
Proof.
  intros (op' & i' & s' & E & Bd & R). inversion E; subst op' i' s'. clear E.
  destruct R as [R | (b & m1 & A & S & ->)]; [left; exact R |].
  right. exists b. split; [reflexivity |].
  split; [eapply Mem.fresh_block_alloc; eauto |].
  split.
  - intros o Ho. eapply Mem.perm_store_1; [exact S |].
    eapply Mem.perm_alloc_2; [exact A | lia].
  - eapply Mem.unchanged_on_trans.
    + eapply Mem.alloc_unchanged_on; eauto.
    + eapply Mem.store_unchanged_on; [exact S |].
      intros o Ho V. eapply Mem.fresh_block_alloc; eauto.
Qed.

(** [zcfree]: afterwards no byte of the block from its start, as many
    as its size says, can be read, and no other block has changed. *)
Lemma zcfree_says opaque b m v m' :
  sized_zcfree [opaque; Vptr b Ptrofs.zero] m v m' ->
  exists sz,
    Mem.load Mint64 m b (-8) = Some (Vlong sz) /\
    (forall o k p, -8 <= o < Int64.unsigned sz -> ~ Mem.perm m' b o k p) /\
    Mem.unchanged_on (fun b' _ => b' <> b) m m'.
Proof.
  intros (op' & b' & sz & E & L & F). inversion E; subst op' b'. clear E.
  exists sz. split; [exact L |]. split.
  - intros o k p Ho. eapply Mem.perm_free_2; eauto.
  - eapply Mem.free_unchanged_on; [exact F |].
    intros o Ho N. apply N. reflexivity.
Qed.
