(** * A model of [memcpy] meets its contract, in any program

    The model loads the bytes at the source, as CompCert's
    [Mem.loadbytes] loads them, stores them at the destination, as
    [Mem.storebytes] stores them, and answers the destination.  That is
    the claim about bytes for [memcpy].

    The model has a result only where the two ranges do not overlap.
    Of a copy of bytes onto themselves it says nothing, as C does. *)
Require Import VST.floyd.proofauto.
Require Import VST.veric.semax_ext VST.veric.juicy_extspec VST.veric.juicy_mem.
Require Import VST.veric.SequentialClight VST.veric.res_predicates.
Require Import VST.sepcomp.extspec.
Require Import VST.msl.age_to.
Require Import VST.veric.juicy_mem_lemmas VST.veric.Memory.
Require Import Rebuilt Ghost AfterCall ExtSpec.
From fvzlib.proofs.lib Require Import OutsideSound.
Require Import BytesAt BytesData AfterStore MemBytes SetGet MemsetModel.

Definition memcpy_ef : external_function :=
  EF_external "memcpy"
    (mksignature (AST.Xptr :: AST.Xptr :: AST.Xlong :: nil) AST.Xptr cc_default).

(** What the model of [memcpy] does. *)
Definition model_memcpy (args : list val) (m : mem) (v : val) (m' : mem) : Prop :=
  exists bp op bq oq n bytes,
    args = [Vptr bp op; Vptr bq oq; Vlong n] /\
    (bq <> bp \/
     Ptrofs.unsigned oq + Int64.unsigned n <= Ptrofs.unsigned op \/
     Ptrofs.unsigned op + Int64.unsigned n <= Ptrofs.unsigned oq) /\
    Mem.loadbytes m bq (Ptrofs.unsigned oq) (Int64.unsigned n) = Some bytes /\
    Mem.storebytes m bp (Ptrofs.unsigned op) bytes = Some m' /\
    v = Vptr bp op.

Section CS.
Context {cs : compspecs}.

(** The contract, as it is written for a program. *)
Definition memcpy_funspec : funspec :=
  WITH shq : share, shp : share, p : val, q : val, n : Z, contents : list int
  PRE [ tptr tvoid, tptr tvoid, tulong ]
    PROP (readable_share shq; writable_share shp; 0 <= n <= Int.max_unsigned)
    PARAMS (p; q; Vlong (Int64.repr n))
    SEP (data_at shq (tarray tuchar n) (map Vint contents) q;
         data_at_ shp (tarray tuchar n) p)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (p)
    SEP (data_at shq (tarray tuchar n) (map Vint contents) q;
         data_at shp (tarray tuchar n) (map Vint contents) p).

Section PROGRAM.
Variables (ext_link : Strings.String.string -> ident) (fs : funspecs).
Hypothesis NR : funspecs_norepeat fs.
Hypothesis Hin : In (ext_link "memcpy"%string, memcpy_funspec) fs.

Local Notation Es := (add_funspecs NullExtension.Espec ext_link fs).

Theorem model_memcpy_meets :
  forall (w : ext_spec_type (@OK_spec Es) memcpy_ef) ge_s tys args z jm0,
    ext_spec_pre (@JE_spec _ (@OK_spec Es)) memcpy_ef w ge_s tys args z jm0 ->
    (exists v m', model_memcpy args (m_dry jm0) v m') /\
    forall v m', model_memcpy args (m_dry jm0) v m' ->
      mem_evolve (m_dry jm0) m' /\
      forall jm, @rebuilt Es jm0 jm z -> m_dry jm = m' ->
        ext_spec_post (@JE_spec _ (@OK_spec Es)) memcpy_ef w
          ge_s AST.Xptr (Some v) z jm.
Proof.
  intros w ge_s tys args z jm0 Hp0.
  destruct (@add_funspecs_ext_spec ext_link unit (@OK_spec NullExtension.Espec)
              fs "memcpy"%string _ _ _ _ _ _ _ NR Hin w)
    as (fr & t & Hpre & Hpost).
  destruct (Hpre _ _ _ _ _ Hp0) as (Hty & phi0 & phi1 & J & HP & Nec & EC).
  clear Hpre.
  specialize (Hpost ge_s AST.Xptr).
  destruct t as (ts & (((((shq & shp) & p) & q) & n) & contents)).
  simpl in HP, Hpost.
  unfold PROPx, PARAMSx, GLOBALSx, LOCALx, SEPx, argsassert2assert, local, lift1 in HP.
  simpl in HP. unfold_lift in HP. simpl in HP.
  destruct HP as [(Rq & Wp & Nr & _) [Eargs [_ HS]]].
  assert (Ea : args = [p; q; Vlong (Int64.repr n)]) by exact Eargs.
  clear Eargs. subst args.
  rewrite sepcon_emp in HS.
  destruct HS as (phiS & phiD & JSD & HSrc & HDst).
  (* what the two arrays say of where they are and how long *)
  assert (FS : field_compatible (tarray tuchar n) [] q /\
               Zlength contents = n).
  { destruct (data_at_local_facts shq (tarray tuchar n) (map Vint contents) q) as [D].
    apply D in HSrc. destruct HSrc as [FC VF].
    split; [exact FC |].
    rewrite value_fits_eq in VF. simpl in VF. destruct VF as [L _].
    unfold unfold_reptype in L. simpl in L.
    rewrite Zlength_map in L. lia. }
  destruct FS as (FCq & Lc). subst n.
  pose proof HSrc as HSrc0.
  destruct q as [| | | | | bq oq]; try (destruct FCq as [X _]; contradiction X).
  rewrite data_at__memory_block in HDst. destruct HDst as [FCp MB].
  destruct p as [| | | | | bp op]; try (destruct FCp as [X _]; contradiction X).
  pose proof (Zlength_nonneg contents) as Ln.
  simpl sizeof in MB. rewrite Z.max_r in MB by lia. rewrite Z.mul_1_l in MB.
  destruct MB as [Hbound HB].
  assert (Hbp : Ptrofs.unsigned op + Zlength contents < Ptrofs.modulus)
    by exact Hbound.
  assert (Hbq : Ptrofs.unsigned oq + Zlength contents < Ptrofs.modulus).
  { destruct FCq as (_ & _ & SZ & _). simpl in SZ.
    rewrite Z.max_r in SZ by lia. lia. }
  pose proof (Ptrofs.unsigned_range op) as Rop.
  pose proof (Ptrofs.unsigned_range oq) as Roq.
  assert (HVd : predicates_hered.app_pred
                  (VALspec_range (Zlength contents) shp (bp, Ptrofs.unsigned op)) phiD).
  { rewrite mapsto_memory_block.memory_block'_eq in HB by (rewrite ?Z2Nat.id; lia).
    unfold mapsto_memory_block.memory_block'_alt in HB.
    rewrite if_true in HB by (apply writable_readable; exact Wp).
    rewrite Z2Nat.id in HB by lia. exact HB. }
  (* the bytes at the source *)
  rewrite <- (Ptrofs.repr_unsigned oq) in HSrc.
  destruct (data_at_bytes shq contents bq (Ptrofs.unsigned oq) Rq
              ltac:(lia) ltac:(lia)) as [DB].
  apply DB in HSrc. destruct HSrc as (bts & (Lbts & Mbts) & BS).
  (* the parts of the memory *)
  destruct (sepalg.join_assoc (sepalg.join_comm JSD) J) as (phiS1 & J1 & J2).
  destruct (sepalg.join_assoc J1 (sepalg.join_comm J2)) as (y & _ & JS).
  pose proof (known_bytes_in_memory jm0 phiS y shq _ _ bq _ JS BS) as KB.
  assert (LB : Mem.loadbytes (m_dry jm0) bq (Ptrofs.unsigned oq) (Zlength contents)
               = Some (map Byte bts)).
  { destruct (Mem.range_perm_loadbytes (m_dry jm0) bq (Ptrofs.unsigned oq)
                (Zlength contents)) as [bytes LD].
    { intros o Ho. apply (KB o Ho). }
    rewrite LD. f_equal.
    destruct (VST.sepcomp.mem_lemmas.loadbytes_D _ _ _ _ _ LD) as (_ & ->).
    rewrite <- Lbts, Zlength_correct, Nat2Z.id.
    apply getN_bytes. intros i Hi.
    destruct (KB (Ptrofs.unsigned oq + i) ltac:(lia)) as (C & _).
    unfold contents_at in C. simpl in C. rewrite C.
    unfold bytes_fun. simpl. f_equal. f_equal. lia. }
  assert (Lmb : Zlength (map Byte bts) = Zlength contents)
    by (rewrite Zlength_map; exact Lbts).
  (* the two ranges do not overlap *)
  assert (Disj : bq <> bp \/
                 Ptrofs.unsigned oq + Zlength contents <= Ptrofs.unsigned op \/
                 Ptrofs.unsigned op + Zlength contents <= Ptrofs.unsigned oq).
  { destruct (peq bq bp) as [Eb | Nb]; [| left; exact Nb].
    destruct (zle (Ptrofs.unsigned oq + Zlength contents) (Ptrofs.unsigned op));
      [right; left; lia |].
    destruct (zle (Ptrofs.unsigned op + Zlength contents) (Ptrofs.unsigned oq));
      [right; right; lia |].
    exfalso. subst bq.
    apply (written_not_read _ _ _ _ _ _ _ _ _ _ _ JSD Rq Wp BS HVd
             (Z.max (Ptrofs.unsigned oq) (Ptrofs.unsigned op))); lia. }
  split.
  - (* the bytes can be loaded and stored *)
    destruct (Mem.range_perm_storebytes (m_dry jm0) bp (Ptrofs.unsigned op)
                (map Byte bts)) as [m' S].
    { intros o Ho. rewrite <- Zlength_correct, Lmb in Ho.
      destruct (written_range _ _ _ _ _ _ _ J2 Wp HVd o)
        as (sh1 & nsh1 & sh3 & rsh3 & v & pp & E1 & E3 & Jsh); [lia |].
      pose proof (juicy_mem_access jm0 (bp, o)) as AC. rewrite E3 in AC.
      unfold Mem.perm. unfold access_at in AC. simpl in AC. rewrite AC.
      pose proof (join_writable1 Jsh Wp) as W3.
      unfold perm_of_sh. rewrite if_true by (apply writable_writable0; exact W3).
      destruct (eq_dec sh3 Share.top); constructor. }
    exists (Vptr bp op), m', bp, op, bq, oq, (Int64.repr (Zlength contents)),
      (map Byte bts).
    split; [reflexivity |].
    rewrite Int64.unsigned_repr by rep_lia.
    split; [exact Disj |].
    split; [exact LB |]. split; [exact S | reflexivity].
  - intros v m' (bp' & op' & bq' & oq' & n' & bytes & Eq & _ & L & S & ->).
    inversion Eq; subst bp' op' bq' oq' n'. clear Eq.
    rewrite Int64.unsigned_repr in L by rep_lia.
    rewrite LB in L. inversion L; subst bytes. clear L.
    split; [eapply store_mem_evolve; exact S |].
    intros jm RB <-.
    rewrite <- Lmb in HVd.
    destruct (rebuilt_after_store jm0 jm z bp _ (map Byte bts) shp phiD phiS1
                RB S J2 Wp HVd EC) as (qD & JqD & BA).
    set (k := ageable.level jm).
    assert (Lk : (k <= ageable.level phiS1)%nat).
    { destruct RB as (Lv & _ & _).
      apply VST.msl.age_sepalg.join_level in J2. destruct J2 as [_ E].
      rewrite E. exact Lv. }
    pose proof (age_to_join_eq k phiS phi1 phiS1 J1 Lk) as JA.
    destruct (sepalg.join_assoc (sepalg.join_comm JA) (sepalg.join_comm JqD))
      as (q0 & Jq0 & Jq1).
    apply Hpost. exists q0, (age_to k phi1).
    split; [apply sepalg.join_comm; exact Jq1 |].
    split; [| eapply ageable.necR_trans; [exact Nec | apply age_to_necR]].
    unfold PROPx, LOCALx, SEPx, local, lift1. simpl. unfold_lift. simpl.
    split; [exact I |].
    split; [split; [split; [reflexivity | discriminate] | exact I] |].
    rewrite sepcon_emp.
    exists (age_to k phiS), qD. split; [exact Jq0 |]. split.
    + (* the source is as it was *)
      eapply predicates_hered.pred_nec_hereditary; [apply age_to_necR | exact HSrc0].
    + (* the destination holds the bytes that were loaded *)
      pose proof (bytes_data_at shp bts bp (Ptrofs.unsigned op)
                    (contents_at (m_dry jm)) (writable_readable Wp)) as BD.
      rewrite Lbts in BD. rewrite Ptrofs.repr_unsigned in BD. rewrite Mbts in BD.
      specialize (BD ltac:(lia) ltac:(lia)).
      assert (Hc : forall i, 0 <= i < Zlength contents ->
                contents_at (m_dry jm) (bp, Ptrofs.unsigned op + i)
                = Byte (Znth i bts)).
      { intros i Hi. unfold contents_at. simpl.
        rewrite (Mem.storebytes_mem_contents _ _ _ _ _ S). rewrite Maps.PMap.gss.
        rewrite get_setN_at by (rewrite Lmb; lia).
        rewrite Znth_map by lia. reflexivity. }
      specialize (BD Hc). rewrite Lmb in BA.
      destruct BD as [BD]. apply BD. exact BA.
Qed.
End PROGRAM.
End CS.
