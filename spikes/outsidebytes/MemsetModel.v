(** * A model of [memset] meets its contract, in any program

    The model stores the byte, as many times as asked, as CompCert's
    [Mem.storebytes] stores bytes, and answers the pointer it was
    given.  That is a claim about bytes. *)
Require Import VST.floyd.proofauto.
Require Import VST.veric.semax_ext VST.veric.juicy_extspec VST.veric.juicy_mem.
Require Import VST.veric.SequentialClight VST.veric.res_predicates.
Require Import VST.sepcomp.extspec.
Require Import VST.msl.age_to.
Require Import VST.veric.juicy_mem_lemmas VST.veric.Memory.
Require Import Rebuilt Ghost AfterCall ExtSpec BytesAt BytesData AfterStore.
From fvzlib.proofs.lib Require Import OutsideSound.

Definition memset_ef : external_function :=
  EF_external "memset"
    (mksignature (AST.Xptr :: AST.Xint :: AST.Xlong :: nil) AST.Xptr cc_default).

(** What the model of [memset] does. *)
Definition model_memset (args : list val) (m : mem) (v : val) (m' : mem) : Prop :=
  exists b ofs c n,
    args = [Vptr b ofs; Vint c; Vlong n] /\
    Mem.storebytes m b (Ptrofs.unsigned ofs)
      (repeat (Byte (Byte.repr (Int.unsigned c))) (Z.to_nat (Int64.unsigned n)))
    = Some m' /\
    v = Vptr b ofs.

Lemma store_mem_evolve m b lo bytes m' :
  Mem.storebytes m b lo bytes = Some m' -> mem_evolve m m'.
Proof.
  intros S loc.
  destruct (storebytes_other _ _ _ _ _ S) as (Acc & _).
  rewrite <- (Acc loc).
  destruct (access_at m loc Cur) as [[] |]; auto.
Qed.

Section CS.
Context {cs : compspecs}.

(** The contract, as it is written for a program. *)
Definition memset_funspec : funspec :=
  WITH sh : share, p : val, c : Z, n : Z
  PRE [ tptr tvoid, tint, tulong ]
    PROP (writable_share sh; 0 <= c <= 255; 0 <= n <= Int.max_unsigned)
    PARAMS (p; Vint (Int.repr c); Vlong (Int64.repr n))
    SEP (memory_block sh n p)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (p)
    SEP (data_at sh (tarray tuchar n) (Zrepeat (Vint (Int.repr c)) n) p).

Section PROGRAM.
Variables (ext_link : Strings.String.string -> ident) (fs : funspecs).
Hypothesis NR : funspecs_norepeat fs.
Hypothesis Hin : In (ext_link "memset"%string, memset_funspec) fs.

Local Notation Es := (add_funspecs NullExtension.Espec ext_link fs).

Theorem model_memset_meets :
  forall (w : ext_spec_type (@OK_spec Es) memset_ef) ge_s tys args z jm0,
    ext_spec_pre (@JE_spec _ (@OK_spec Es)) memset_ef w ge_s tys args z jm0 ->
    (exists v m', model_memset args (m_dry jm0) v m') /\
    forall v m', model_memset args (m_dry jm0) v m' ->
      mem_evolve (m_dry jm0) m' /\
      forall jm, @rebuilt Es jm0 jm z -> m_dry jm = m' ->
        ext_spec_post (@JE_spec _ (@OK_spec Es)) memset_ef w
          ge_s AST.Xptr (Some v) z jm.
Proof.
  intros w ge_s tys args z jm0 Hp0.
  destruct (@add_funspecs_ext_spec ext_link unit (@OK_spec NullExtension.Espec)
              fs "memset"%string _ _ _ _ _ _ _ NR Hin w)
    as (fr & t & Hpre & Hpost).
  destruct (Hpre _ _ _ _ _ Hp0) as (Hty & phi0 & phi1 & J & HP & Nec & EC).
  clear Hpre.
  specialize (Hpost ge_s AST.Xptr).
  destruct t as (ts & (((sh & p) & c) & n)). simpl in HP, Hpost.
  unfold PROPx, PARAMSx, GLOBALSx, LOCALx, SEPx, argsassert2assert, local, lift1 in HP.
  simpl in HP. unfold_lift in HP. simpl in HP.
  destruct HP as [(W & Cr & Nr & _) [Eargs [_ HS]]].
  assert (Ea : args = [p; Vint (Int.repr c); Vlong (Int64.repr n)])
    by exact Eargs.
  clear Eargs. subst args.
  rewrite sepcon_emp in HS.
  destruct p as [| | | | | b ofs]; try contradiction HS.
  destruct HS as [Hbound HB].
  assert (Hb : Ptrofs.unsigned ofs + n < Ptrofs.modulus) by exact Hbound.
  pose proof (Ptrofs.unsigned_range ofs) as Ro.
  set (bytes := repeat (Byte (Byte.repr c)) (Z.to_nat n)).
  assert (Lb : Zlength bytes = n)
    by (unfold bytes; rewrite Zlength_correct, repeat_length, Z2Nat.id; lia).
  assert (HV : predicates_hered.app_pred
                 (VALspec_range (Zlength bytes) sh (b, Ptrofs.unsigned ofs)) phi0).
  { rewrite Lb.
    rewrite mapsto_memory_block.memory_block'_eq in HB by (rewrite ?Z2Nat.id; lia).
    unfold mapsto_memory_block.memory_block'_alt in HB.
    rewrite if_true in HB by (apply writable_readable; exact W).
    rewrite Z2Nat.id in HB by lia. exact HB. }
  split.
  - (* the bytes can be stored *)
    destruct (Mem.range_perm_storebytes (m_dry jm0) b (Ptrofs.unsigned ofs) bytes)
      as [m' S].
    { intros o Ho. rewrite <- Zlength_correct, Lb in Ho.
      destruct (written_range _ _ _ _ _ _ _ J W HV o)
        as (sh1 & nsh1 & sh3 & rsh3 & v & pp & E1 & E3 & Jsh); [lia |].
      pose proof (juicy_mem_access jm0 (b, o)) as AC. rewrite E3 in AC.
      unfold Mem.perm. unfold access_at in AC. simpl in AC. rewrite AC.
      pose proof (join_writable1 Jsh W) as W3.
      unfold perm_of_sh. rewrite if_true by (apply writable_writable0; exact W3).
      destruct (eq_dec sh3 Share.top); constructor. }
    exists (Vptr b ofs), m', b, ofs, (Int.repr c), (Int64.repr n).
    split; [reflexivity |]. split; [| reflexivity].
    rewrite Int.unsigned_repr, Int64.unsigned_repr by rep_lia. exact S.
  - intros v m' (b' & ofs' & c' & n' & Eq & S & ->).
    inversion Eq; subst b' ofs' c' n'. clear Eq.
    rewrite Int.unsigned_repr, Int64.unsigned_repr in S by rep_lia.
    fold bytes in S.
    split; [eapply store_mem_evolve; exact S |].
    intros jm RB <-.
    destruct (rebuilt_after_store jm0 jm z b _ bytes sh phi0 phi1 RB S J W HV EC)
      as (q0 & Jq & BA).
    apply Hpost. exists q0, (age_to (ageable.level jm) phi1).
    split; [exact Jq |].
    split; [| eapply ageable.necR_trans; [exact Nec | apply age_to_necR]].
    unfold PROPx, LOCALx, SEPx, local, lift1. simpl. unfold_lift. simpl.
    split; [exact I |].
    split; [split; [split; [reflexivity | discriminate] | exact I] |].
    rewrite sepcon_emp.
    (* the bytes now there are the array the contract says *)
    pose proof (bytes_data_at sh (Zrepeat (Byte.repr c) n) b (Ptrofs.unsigned ofs)
                  (contents_at (m_dry jm)) (writable_readable W)) as BD.
    rewrite Zlength_Zrepeat in BD by lia.
    rewrite Ptrofs.repr_unsigned in BD.
    replace (map Vubyte (Zrepeat (Byte.repr c) n))
      with (Zrepeat (Vint (Int.repr c)) n) in BD.
    2: { unfold Zrepeat. rewrite map_repeat. f_equal. unfold Vubyte.
         rewrite Byte.unsigned_repr by rep_lia. reflexivity. }
    specialize (BD ltac:(lia) ltac:(lia)).
    assert (Hc : forall i, 0 <= i < n ->
              contents_at (m_dry jm) (b, Ptrofs.unsigned ofs + i)
              = Byte (Znth i (Zrepeat (Byte.repr c) n))).
    { intros i Hi. rewrite Znth_Zrepeat by lia.
      unfold contents_at. simpl.
      rewrite (Mem.storebytes_mem_contents _ _ _ _ _ S). rewrite Maps.PMap.gss.
      pose proof (Mem.setN_in bytes (Ptrofs.unsigned ofs) (Ptrofs.unsigned ofs + i)
                    (Maps.PMap.get b (Mem.mem_contents (m_dry jm0)))) as IN.
      rewrite <- Zlength_correct, Lb in IN. specialize (IN ltac:(lia)).
      apply repeat_spec in IN. exact IN. }
    specialize (BD Hc). rewrite Lb in BA.
    destruct BD as [BD]. apply BD. exact BA.
Qed.
End PROGRAM.
End CS.
