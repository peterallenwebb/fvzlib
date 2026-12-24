(** * A model of the two memory functions that keeps the size of each
      block, as CompCert's [malloc] does

    The model of [AllocModel.v] frees as many bytes as the token says,
    and the token is no part of the bytes of memory: what that model's
    [zcfree] does cannot be said of the bytes alone.

    Here [zcalloc] makes a block with eight bytes more, before the
    block the caller gets, and writes the size there.  [zcfree] reads
    the size back and frees that much.  This is what CompCert's own
    [malloc] and [free] do: [CanHold.v] says so.  Both functions are
    now said of the bytes of memory alone.

    The token is the rest of the block and the eight bytes whole, with
    the size in them.  It also says that the pointer is to the start of
    its block, as a pointer from CompCert's [malloc] is. *)
Require Import VST.floyd.proofauto.
Require Import VST.veric.semax_ext VST.veric.juicy_extspec VST.veric.juicy_mem.
Require Import VST.veric.SequentialClight VST.veric.res_predicates.
Require Import VST.sepcomp.extspec.
Require Import VST.msl.age_to.
Require Import VST.veric.juicy_mem_lemmas VST.veric.Memory.
Require Import Rebuilt Ghost AfterCall ExtSpec BytesAt AfterFresh.
From fvzlib.proofs.lib Require Import OutsideSound.
Require Import SetGet.

Definition zcalloc_ef : external_function :=
  EF_external "zcalloc"
    (mksignature (AST.Xptr :: AST.Xint :: AST.Xint :: nil) AST.Xptr cc_default).
Definition zcfree_ef : external_function :=
  EF_external "zcfree"
    (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xvoid cc_default).

(** Making a block and freeing one change permissions as VST allows. *)
Lemma alloc_mem_evolve m lo hi m' b :
  Mem.alloc m lo hi = (m', b) -> mem_evolve m m'.
Proof.
  intros A loc.
  destruct (adr_range_dec (b, lo) (hi - lo) loc) as [In | Out].
  - destruct (juicy_mem.alloc_dry_updated_on _ _ _ _ _ loc A In) as [E _].
    rewrite E. destruct loc as (b', ofs). destruct In as [<- _].
    pose proof (Mem.alloc_result _ _ _ _ _ A) as Eb.
    assert (N : access_at m (b, ofs) Cur = None).
    { unfold access_at. simpl. subst b. apply Mem.nextblock_noaccess.
      apply Plt_strict. }
    rewrite N. exact I.
  - destruct (juicy_mem.alloc_dry_unchanged_on _ _ loc _ _ _ A Out) as [E _].
    rewrite <- E.
    destruct (access_at m loc Cur) as [[] |]; auto.
Qed.

Lemma free_mem_evolve m b lo hi m' :
  Mem.free m b lo hi = Some m' -> mem_evolve m m'.
Proof.
  intros F (b', ofs).
  destruct (adr_range_dec (b, lo) (hi - lo) (b', ofs)) as [In | Out].
  - destruct In as [<- In].
    destruct (free_access _ _ _ _ _ F ofs) as (Cu & Mx); [lia |].
    rewrite Cu.
    pose proof (Mem.access_max m' b ofs) as AM.
    change (Mem.perm_order'' (access_at m' (b, ofs) Max)
              (access_at m' (b, ofs) Cur)) in AM.
    rewrite Mx in AM.
    destruct (access_at m' (b, ofs) Cur); [contradiction | exact I].
  - destruct (juicy_mem.free_nadr_range_eq _ _ _ _ _ _ _ Out F) as (E & _).
    rewrite <- E.
    destruct (access_at m (b', ofs) Cur) as [[] |]; auto.
Qed.

(** The size of a block, held whole in the eight bytes before it. *)
Definition size_at (p : val) (n : Z) : mpred :=
  match p with
  | Vptr b ofs =>
      (!! (ofs = Ptrofs.zero)
       && address_mapsto Mint64 (Vlong (Int64.repr n)) Share.top (b, -8))%logic
  | _ => FF
  end.

Definition sized_token (p : val) (n : Z) : mpred :=
  (!! (0 <= n) && (memory_block (Share.comp Ews) n p * size_at p n))%logic.

(** The two contracts, as they are written for a program, with this
    token. *)
Definition sized_zcalloc_funspec : funspec :=
  WITH opaque : val, items : Z, size : Z
  PRE [ tptr tvoid, tuint, tuint ]
    PROP (0 <= items <= Int.max_unsigned; 0 <= size <= Int.max_unsigned;
          items * size <= Int.max_unsigned)
    PARAMS (opaque; Vint (Int.repr items); Vint (Int.repr size))
    SEP ()
  POST [ tptr tvoid ]
    EX p : val,
    PROP ()
    RETURN (p)
    SEP (if eq_dec p nullval then emp
         else (!! malloc_compatible (items * size) p
               && (sized_token p (items * size) * memory_block Ews (items * size) p)%logic)).

Definition sized_zcfree_funspec : funspec :=
  WITH opaque : val, p : val, n : Z
  PRE [ tptr tvoid, tptr tvoid ]
    PROP ()
    PARAMS (opaque; p)
    SEP (sized_token p n; memory_block Ews n p)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP ().

(** What the two functions do, of the bytes of memory alone.

    The model of [zcalloc] has a result only where the number of bytes
    asked for fits in 32 bits, which is what the contract asks.  Of
    other calls it says nothing. *)
Definition sized_zcalloc (args : list val) (m : mem) (v : val) (m' : mem) : Prop :=
  exists opaque i s, args = [opaque; Vint i; Vint s] /\
    Int.unsigned i * Int.unsigned s <= Int.max_unsigned /\
    ((v = nullval /\ m' = m) \/
     (exists b m1,
        Mem.alloc m (-8) (Int.unsigned i * Int.unsigned s) = (m1, b) /\
        Mem.store Mint64 m1 b (-8)
          (Vlong (Int64.repr (Int.unsigned i * Int.unsigned s))) = Some m' /\
        v = Vptr b Ptrofs.zero)).

Definition sized_zcfree (args : list val) (m : mem) (v : val) (m' : mem) : Prop :=
  exists opaque b sz, args = [opaque; Vptr b Ptrofs.zero] /\
    Mem.load Mint64 m b (-8) = Some (Vlong sz) /\
    Mem.free m b (-8) (Int64.unsigned sz) = Some m'.

(** The token and the caller's share are the size and the block whole. *)
Lemma token_block_whole p n :
  (sized_token p n * memory_block Ews n p
   |-- !! (0 <= n) && (size_at p n * memory_block Tsh n p))%logic.
Proof.
  unfold sized_token. Intros.
  rewrite <- (memory_block_share_join (Share.comp Ews) Ews Tsh)
    by (apply sepalg.join_comm, join_comp_Tsh).
  entailer!.
Qed.

Lemma whole_token_block p n :
  0 <= n ->
  (size_at p n * memory_block Tsh n p
   |-- sized_token p n * memory_block Ews n p)%logic.
Proof.
  intro Hn. unfold sized_token.
  rewrite <- (memory_block_share_join (Share.comp Ews) Ews Tsh)
    by (apply sepalg.join_comm, join_comp_Tsh).
  entailer!.
Qed.

Lemma decode_encode_long x :
  decode_val Mint64 (encode_val Mint64 (Vlong x)) = Vlong x.
Proof.
  pose proof (decode_encode_val_general (Vlong x) Mint64 Mint64) as D.
  exact D.
Qed.

Lemma store_after_alloc_evolve m lo hi m1 b ch v m' :
  Mem.alloc m lo hi = (m1, b) -> Mem.store ch m1 b lo v = Some m' ->
  mem_evolve m m'.
Proof.
  intros A S loc.
  pose proof (alloc_mem_evolve _ _ _ _ _ A loc) as E.
  replace (access_at m' loc) with (access_at m1 loc); [exact E |].
  unfold access_at. rewrite (Mem.store_access _ _ _ _ _ _ S). reflexivity.
Qed.

(** Known bytes from the start of a block are the block. *)
Local Transparent memory_block.
Lemma bytes_block v N b qb :
  0 <= N < Ptrofs.modulus ->
  predicates_hered.app_pred (bytes_at Share.top v N (b, 0)) qb ->
  predicates_hered.app_pred (memory_block Tsh N (Vptr b Ptrofs.zero)) qb.
Proof.
  intros HN BAb.
  unfold memory_block. rewrite Ptrofs.unsigned_zero.
  split; [change (0 + N < Ptrofs.modulus); lia |].
  rewrite mapsto_memory_block.memory_block'_eq
    by (try rewrite Z2Nat.id by lia; lia).
  unfold mapsto_memory_block.memory_block'_alt.
  rewrite if_true by apply readable_share_top.
  rewrite Z2Nat.id by lia.
  apply (bytes_at_range _ _ _ _ _ BAb).
Qed.
Local Opaque memory_block.

Section PROGRAM.
Variables (ext_link : Strings.String.string -> ident) (fs : funspecs).
Hypothesis NR : funspecs_norepeat fs.

Local Notation Es := (add_funspecs NullExtension.Espec ext_link fs).

Section ZCALLOC.
Hypothesis Hin : In (ext_link "zcalloc"%string, sized_zcalloc_funspec) fs.

Theorem sized_zcalloc_meets :
  forall (w : ext_spec_type (@OK_spec Es) zcalloc_ef) ge_s tys args z jm0,
    ext_spec_pre (@JE_spec _ (@OK_spec Es)) zcalloc_ef w ge_s tys args z jm0 ->
    (exists v m', sized_zcalloc args (m_dry jm0) v m') /\
    forall v m', sized_zcalloc args (m_dry jm0) v m' ->
      mem_evolve (m_dry jm0) m' /\
      forall jm, @rebuilt Es jm0 jm z -> m_dry jm = m' ->
        ext_spec_post (@JE_spec _ (@OK_spec Es)) zcalloc_ef w
          ge_s AST.Xptr (Some v) z jm.
Proof.
  intros w ge_s tys args z jm0 Hp0.
  destruct (@add_funspecs_ext_spec ext_link unit (@OK_spec NullExtension.Espec)
              fs "zcalloc"%string _ _ _ _ _ _ _ NR Hin w)
    as (fr & t & Hpre & Hpost).
  destruct (Hpre _ _ _ _ _ Hp0) as (Hty & phi0 & phi1 & J & HP & Nec & EC).
  clear Hpre.
  specialize (Hpost ge_s AST.Xptr).
  destruct t as (ts & ((op & items) & size)). simpl in HP, Hpost.
  unfold PROPx, PARAMSx, GLOBALSx, LOCALx, SEPx, argsassert2assert, local, lift1 in HP.
  simpl in HP. unfold_lift in HP. simpl in HP.
  destruct HP as [(B1 & B2 & B3 & _) [Eargs [_ Hemp]]].
  assert (Ea : args = [op; Vint (Int.repr items); Vint (Int.repr size)])
    by exact Eargs.
  clear Eargs. subst args.
  split.
  { exists nullval, (m_dry jm0), op, (Int.repr items), (Int.repr size).
    split; [reflexivity |].
    split; [rewrite !Int.unsigned_repr by lia; lia |].
    left; split; reflexivity. }
  intros v m' (opaque & i & s & Eq & _ & Model).
  inversion Eq; subst opaque i s. clear Eq.
  rewrite !Int.unsigned_repr in Model by lia.
  assert (I0 : forall l, sepalg.identity (compcert_rmaps.RML.R.resource_at phi0 l)).
  { assert (X : predicates_hered.app_pred
                  (predicates_hered.allp (fun l => noat l)) phi0)
      by (rewrite <- emp_no; exact Hemp).
    exact X. }
  destruct Model as [[-> ->] | (b & m1 & A & S & ->)].
  - (* null: nothing is changed *)
    split; [reflexivity |].
    intros jm RB E.
    destruct (rebuilt_after_nothing jm0 jm z phi0 phi1 RB E J EC) as (q0 & Jq & Rq0).
    apply Hpost. exists q0, (age_to (ageable.level jm) phi1).
    split; [exact Jq |].
    split; [| eapply ageable.necR_trans; [exact Nec | apply age_to_necR]].
    exists nullval.
    unfold PROPx, LOCALx, SEPx, local, lift1. simpl. unfold_lift. simpl.
    split; [exact I |].
    split; [split; [split; [reflexivity | discriminate] | exact I] |].
    rewrite sepcon_emp.
    assert (X : predicates_hered.app_pred
                  (predicates_hered.allp (fun l => noat l)) q0).
    { intro l. hnf. rewrite Rq0. apply fmap_identity. apply I0. }
    rewrite <- emp_no in X. exact X.
  - (* a new block, with its size before it *)
    split; [eapply store_after_alloc_evolve; eassumption |].
    intros jm RB <-.
    set (N := items * size) in *.
    assert (HN : 0 <= N < Ptrofs.modulus).
    { split; [apply Z.mul_nonneg_nonneg; lia | rep_lia]. }
    destruct (rebuilt_after_fresh jm0 jm z b (-8) (8 + N) phi0 phi1 RB)
      as (q0 & Jq & BA); auto.
    { intro ofs. apply (VST.veric.juicy_mem_ops.JuicyMemOps.juicy_mem_alloc_aux1 _ _ _ _ _ A ofs). }
    { intros ofs Hofs. unfold access_at.
      rewrite (Mem.store_access _ _ _ _ _ _ S).
      destruct (alloc_dry_updated_on _ _ _ _ _ (b, ofs) A) as (Acc & _);
        [split; [reflexivity | lia] | exact Acc]. }
    { intros loc Out.
      destruct (alloc_dry_unchanged_on _ _ loc _ _ _ A) as (A1 & A2).
      { replace (N - -8) with (8 + N) by lia. exact Out. }
      split.
      - rewrite A1. unfold access_at.
        rewrite (Mem.store_access _ _ _ _ _ _ S). reflexivity.
      - intro NN. rewrite (A2 NN). destruct loc as (b', o').
        unfold contents_at. simpl.
        rewrite (Mem.store_mem_contents _ _ _ _ _ _ S).
        destruct (peq b' b) as [-> | Nb];
          [| rewrite Maps.PMap.gso by auto; reflexivity].
        exfalso. apply NN. unfold access_at. simpl.
        apply Mem.nextblock_noaccess.
        rewrite (Mem.alloc_result _ _ _ _ _ A). apply Plt_strict. }
    rewrite (bytes_at_split Share.top _ 8 N (8 + N) b (-8)) in BA by lia.
    destruct BA as (qa & qb & Jab & BAa & BAb).
    change (-8 + 8) with 0 in BAb.
    apply Hpost. exists q0, (age_to (ageable.level jm) phi1).
    split; [exact Jq |].
    split; [| eapply ageable.necR_trans; [exact Nec | apply age_to_necR]].
    exists (Vptr b Ptrofs.zero).
    unfold PROPx, LOCALx, SEPx, local, lift1. simpl. unfold_lift. simpl.
    split; [exact I |].
    split; [split; [split; [reflexivity | discriminate] | exact I] |].
    rewrite sepcon_emp.
    split.
    + rewrite Ptrofs.unsigned_zero. split; [apply Z.divide_0_r | lia].
    + pose proof (whole_token_block (Vptr b Ptrofs.zero) N ltac:(lia)) as [WT].
      apply WT. exists qa, qb. split; [exact Jab |]. split.
      * (* the size, in the eight bytes before the block *)
        unfold size_at. split; [reflexivity |].
        rewrite <- (decode_encode_long (Int64.repr N)).
        refine (bytes_at_chunk Share.top (contents_at (m_dry jm)) Mint64 b (-8)
                  _ _ _ _ _ qa BAa).
        -- apply encode_val_length.
        -- simpl. rep_lia.
        -- exists (-1). reflexivity.
        -- intros o Ho. change (size_chunk Mint64) with 8 in Ho.
           unfold contents_at. simpl.
           rewrite (Mem.store_mem_contents _ _ _ _ _ _ S). rewrite Maps.PMap.gss.
           replace o with (-8 + (o + 8)) at 1 by lia.
           rewrite get_setN_at
             by (rewrite Zlength_correct, encode_val_length; simpl; lia).
           unfold Znth. rewrite if_false by lia.
           replace (o - -8) with (o + 8) by lia. reflexivity.
      * (* the block *)
        apply (bytes_block _ _ _ _ HN BAb).
Qed.
End ZCALLOC.

Section ZCFREE.
Hypothesis Hin : In (ext_link "zcfree"%string, sized_zcfree_funspec) fs.

Theorem sized_zcfree_meets :
  forall (w : ext_spec_type (@OK_spec Es) zcfree_ef) ge_s tys args z jm0,
    ext_spec_pre (@JE_spec _ (@OK_spec Es)) zcfree_ef w ge_s tys args z jm0 ->
    (exists v m', sized_zcfree args (m_dry jm0) v m') /\
    forall v m', sized_zcfree args (m_dry jm0) v m' ->
      mem_evolve (m_dry jm0) m' /\
      forall jm, @rebuilt Es jm0 jm z -> m_dry jm = m' ->
        ext_spec_post (@JE_spec _ (@OK_spec Es)) zcfree_ef w
          ge_s AST.Xvoid (Some v) z jm.
Proof.
  intros w ge_s tys args z jm0 Hp0.
  destruct (@add_funspecs_ext_spec ext_link unit (@OK_spec NullExtension.Espec)
              fs "zcfree"%string _ _ _ _ _ _ _ NR Hin w)
    as (fr & t & Hpre & Hpost).
  destruct (Hpre _ _ _ _ _ Hp0) as (Hty & phi0 & phi1 & J & HP & Nec & EC).
  clear Hpre.
  specialize (Hpost ge_s AST.Xvoid).
  destruct t as (ts & ((op & p) & n)). simpl in HP, Hpost.
  unfold PROPx, PARAMSx, GLOBALSx, LOCALx, SEPx, argsassert2assert, local, lift1 in HP.
  simpl in HP. unfold_lift in HP. simpl in HP.
  destruct HP as [_ [Eargs [_ HS]]].
  assert (Ea : args = [op; p]) by exact Eargs. clear Eargs. subst args.
  rewrite sepcon_emp in HS.
  pose proof (token_block_whole p n) as [TB]. apply TB in HS. clear TB.
  destruct HS as [Hn (qa & qb & Jab & HA & HB)].
  assert (Hn' : 0 <= n) by exact Hn. clear Hn.
  destruct p as [| | | | | b ofs]; try contradiction HA.
  unfold size_at in HA. destruct HA as [Ez HA].
  assert (Ez' : ofs = Ptrofs.zero) by exact Ez. clear Ez. subst ofs.
  destruct HB as [Hbound HB].
  assert (Hb : Ptrofs.unsigned Ptrofs.zero + n < Ptrofs.modulus) by exact Hbound.
  rewrite Ptrofs.unsigned_zero in Hb, HB.
  (* the size and the block are one range, owned whole *)
  assert (HV : predicates_hered.app_pred
                 (VALspec_range (8 + n) Share.top (b, -8)) phi0).
  { rewrite (VALspec_range_split2 8 n (8 + n)) by lia.
    exists qa, qb. split; [exact Jab |]. split.
    - apply (address_mapsto_VALspec_range Mint64 _ _ _ _ HA).
    - change (-8 + 8) with 0.
      rewrite mapsto_memory_block.memory_block'_eq in HB
        by (rewrite ?Z2Nat.id; lia).
      unfold mapsto_memory_block.memory_block'_alt in HB.
      rewrite if_true in HB by apply readable_share_top.
      rewrite Z2Nat.id in HB by lia. exact HB. }
  (* the size can be read *)
  assert (HL : Mem.load Mint64 (m_dry jm0) b (-8) = Some (Vlong (Int64.repr n))).
  { apply core_load_load'. apply assert_lemmas.mapsto_core_load with Share.top.
    destruct (sepalg.join_assoc Jab J) as (r & Jr & Jq).
    exists qa, r. split; [exact Jq |]. split; [exact HA | exact I]. }
  assert (Un : Int64.unsigned (Int64.repr n) = n)
    by (apply Int64.unsigned_repr; rep_lia).
  pose proof (owned_whole _ _ _ _ _ _ J HV) as Own.
  split.
  - destruct (Mem.range_perm_free (m_dry jm0) b (-8) (-8 + (8 + n))) as [m' F].
    { intros ofs' Hofs'. destruct (Own ofs' Hofs') as ((rsh & v & pp & E0) & _).
      pose proof (juicy_mem_access jm0 (b, ofs')) as AC. rewrite E0 in AC.
      unfold Mem.perm. unfold access_at in AC. simpl in AC. rewrite AC.
      unfold perm_of_res. simpl. change Share.top with fullshare.
      rewrite perm_of_sh_fullshare. constructor. }
    exists Vundef, m', op, b, (Int64.repr n).
    split; [reflexivity |]. split; [exact HL |].
    rewrite Un. replace (-8 + (8 + n)) with n in F by lia. exact F.
  - intros v m' (op' & b' & sz & Eq & L & F).
    inversion Eq; subst op' b'. clear Eq.
    rewrite HL in L. inversion L; subst sz. clear L.
    rewrite Un in F.
    assert (F' : Mem.free (m_dry jm0) b (-8) (-8 + (8 + n)) = Some m')
      by (replace (-8 + (8 + n)) with n by lia; exact F).
    split; [eapply free_mem_evolve; exact F |].
    intros jm RB <-.
    destruct (rebuilt_after_free jm0 jm z b (-8) (8 + n) phi0 phi1 RB F' J HV EC)
      as (q0 & Jq & Iq).
    apply Hpost. exists q0, (age_to (ageable.level jm) phi1).
    split; [exact Jq |].
    split; [| eapply ageable.necR_trans; [exact Nec | apply age_to_necR]].
    unfold PROPx, LOCALx, SEPx, local, lift1. simpl. unfold_lift. simpl.
    split; [exact I |]. split; [exact I |].
    assert (X : predicates_hered.app_pred
                  (predicates_hered.allp (fun l => noat l)) q0)
      by (intro l; exact (Iq l)).
    rewrite <- emp_no in X. exact X.
Qed.
End ZCFREE.
End PROGRAM.
