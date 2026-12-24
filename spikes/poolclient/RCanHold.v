(** * The hypothesis about [report] can hold

    [report_can_hold]: an outside function [report] that changes no
    memory meets the contract [RStatement.report_spec].

    [report_rel] is a relation for [report]: it takes an answer, a
    pointer and a length, emits one event that carries the answer, the
    length and whatever integer the world answers, and changes
    nothing.  It does not look at the bytes, and the event carries
    none of them.
    [report_rel_ok]: it has CompCert's ten properties.
    [report_rel_meets]: wherever the precondition holds it has a
    result, and every result it has meets the contract.

    Not here: the hypothesis whole.  [outside_functions_meet] speaks of
    every outside function.  This shows that a relation exists that
    does what is asked of [report]. *)
Require Import VST.floyd.proofauto.
Require Import VST.veric.juicy_base.
Require Import VST.veric.juicy_mem VST.veric.juicy_mem_lemmas VST.veric.juicy_mem_ops.
Require Import VST.veric.res_predicates VST.veric.shares VST.veric.juicy_extspec.
Require Import VST.veric.semax VST.veric.semax_ext.
Require Import VST.veric.age_to_resource_at.
Require Import VST.msl.age_to.
Require Import VST.veric.ghosts VST.veric.ghost_PCM VST.veric.own.
Require Import VST.sepcomp.extspec.
Require Import VST.floyd.extcall_lemmas.
Require Import compcert.common.Events.
Require Import Rebuilt ExtSpec.
From fvzlib.proofs.lib Require Import OutsideSound.
Require Import GhostNext SplitNext AfterNext.
Require Import AllocAPI.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import inflate_clight.
Require Import InitContracts.
Require prog_clight PoolSize Base PoolContracts.
Require Import ZWhole ZClient RStatement.

Notation prog := ZClient.split_prog (only parsing).
Notation Gprog := RStatement.Gr (only parsing).
Notation Espec := RStatement.Espec (only parsing).

Lemma Gprog_norepeat : funspecs_norepeat Gprog.
Proof. apply compute_funspecs_norepeat_e. reflexivity. Qed.

Lemma report_in :
  In (ext_link_prog prog "report"%string, snd report_spec) Gprog.
Proof. unfold Gprog. repeat (first [ left; reflexivity | right ]). Qed.

Theorem report_can_hold :
  forall (w : ext_spec_type (@OK_spec Espec) report_ef) ge_s tys args z jm0,
    ext_spec_pre (@JE_spec _ (@OK_spec Espec)) report_ef w ge_s tys args z jm0 ->
    forall v jm, @rebuilt Espec jm0 jm z -> m_dry jm = m_dry jm0 ->
      ext_spec_post (@JE_spec _ (@OK_spec Espec)) report_ef w ge_s AST.Xvoid
        (Some v) z jm.
Proof.
  intros w ge_s tys args z jm0 P v jm RB E.
  destruct (@add_funspecs_ext_spec (ext_link_prog prog) unit
              (@OK_spec NullExtension.Espec) Gprog "report"%string
              _ _ _ _ _ _ _ Gprog_norepeat report_in w)
    as (fr & t & Hpre & Hpost).
  destruct (Hpre _ _ _ _ _ P) as (Hty & phi0 & phi1 & J & HP & Nec & EC).
  apply Hpost. clear Hpre Hpost.
  destruct t as (ts & (((((sh & status) & out) & n) & p) & gv)). simpl in HP |- *.
  unfold PROPx, PARAMSx, GLOBALSx, LOCALx, SEPx, argsassert2assert, local, lift1
    in HP.
  simpl in HP. unfold_lift in HP. simpl in HP.
  destruct HP as [(Rsh & _) [_ [_ HS]]].
  destruct HS as (pa & pb & Jab & Ha & Hb).
  destruct (join_assoc Jab J) as (pc & Jbc & Jac).
  destruct z.
  destruct (@rebuilt_after_nothing_next Espec jm0 jm tt tt tt pa pc RB E Jac EC Ha)
    as (q0 & Jq & Hq).
  (* the pool's part is as it was, only older *)
  set (k := level jm) in *.
  assert (Lk : (k <= level pc)%nat).
  { apply join_level in Jac. destruct Jac as [_ ->].
    rewrite <- level_juice_level_phi. destruct RB as (Lv & _). exact Lv. }
  pose proof (age_to_join_eq k _ _ _ Jbc Lk) as Jbc'.
  apply join_comm in Jbc'. apply join_comm in Jq.
  destruct (join_assoc Jbc' Jq) as (q & Jq1 & Jq2).
  exists q, (age_to k phi1).
  split; [apply join_comm; exact Jq2 |].
  split; [| eapply ageable.necR_trans; [exact Nec | apply age_to_necR]].
  unfold PROPx, LOCALx, SEPx, local, lift1. simpl. unfold_lift. simpl.
  split; [exact I |]. split; [exact I |].
  exists q0, (age_to k pb).
  split; [apply join_comm; exact Jq1 |].
  split; [exact Hq |].
  eapply pred_nec_hereditary; [apply age_to_necR | exact Hb].
Qed.

(** ** A relation for [report] *)
Definition report_rel (ge : Senv.t) (args : list val) (m : mem) (t : trace)
    (v : val) (m' : mem) : Prop :=
  exists st b ofs n x,
    args = [Vint st; Vptr b ofs; Vlong n] /\
    t = [Event_syscall "report" [EVint st; EVlong n] (EVint x)] /\
    v = Vundef /\ m' = m.

Lemma report_rel_ok : extcall_properties report_rel (ef_sig report_ef).
Proof.
  constructor.
  - (* return type *)
    intros ge vargs m1 t vres m2 (st & b & ofs & n & x & -> & -> & -> & ->). exact I.
  - (* change of globalenv *)
    intros ge1 ge2 vargs m1 t vres m2 _ H. exact H.
  - (* valid blocks *)
    intros ge vargs m1 t vres m2 b0 (st & b & ofs & n & x & -> & -> & -> & ->) V. exact V.
  - (* perms *)
    intros ge vargs m1 t vres m2 b0 ofs0 p (st & b & ofs & n & x & -> & -> & -> & ->) V P.
    exact P.
  - (* readonly *)
    intros ge vargs m1 t vres m2 b0 ofs0 n0 bytes
      (st & b & ofs & n & x & -> & -> & -> & ->) V L0 NW. exact L0.
  - (* extensions *)
    intros ge vargs m1 t vres m2 m1' vargs' (st & b & ofs & n & x & -> & -> & -> & ->) EXT LD.
    inversion LD as [| a1 a2 l1 l2 L1 LD2]; subst.
    inversion LD2 as [| a3 a4 l3 l4 L2 LD3]; subst.
    inversion LD3 as [| a5 a6 l5 l6 L3 LD4]; subst.
    inversion LD4; subst. inversion L1; subst. inversion L2; subst.
    inversion L3; subst.
    exists Vundef, m1'.
    split; [exists st, b, ofs, n, x; auto |].
    split; [constructor |]. split; [exact EXT |].
    apply Mem.unchanged_on_refl.
  - (* injections *)
    intros ge1 ge2 vargs m1 t vres m2 f m1' vargs' SI
      (st & b & ofs & n & x & -> & -> & -> & ->) MI VI.
    inversion VI as [| a1 a2 l1 l2 L1 VI2]; subst.
    inversion VI2 as [| a3 a4 l3 l4 L2 VI3]; subst.
    inversion VI3 as [| a5 a6 l5 l6 L3 VI4]; subst.
    inversion VI4; subst. inversion L1; subst. inversion L2; subst.
    inversion L3; subst.
    exists f, Vundef, m1'.
    split; [eexists st, _, _, n, x; auto |].
    split; [constructor |]. split; [exact MI |].
    split; [apply Mem.unchanged_on_refl |].
    split; [apply Mem.unchanged_on_refl |].
    split; [apply inject_incr_refl | red; intros; congruence].
  - (* trace length *)
    intros ge vargs m t vres m' (st & b & ofs & n & x & -> & -> & -> & ->). simpl. lia.
  - (* receptive *)
    intros ge vargs m t1 vres1 m1 t2 (st & b & ofs & n & x & -> & -> & -> & ->) MT.
    inversion MT as [| id args res1 res2 V1 V2 Ty | | |]; subst.
    destruct res2; simpl in Ty; try discriminate Ty.
    exists Vundef, m. exists st, b, ofs, n, i. auto.
  - (* determ *)
    intros ge vargs m t1 vres1 m1 t2 vres2 m2
      (st & b & ofs & n & x & -> & -> & -> & ->)
      (st' & b' & ofs' & n' & x' & E & -> & -> & ->).
    inversion E; subst.
    split.
    + apply match_traces_syscall; simpl; auto.
    + intros _. split; reflexivity.
Qed.

(** Wherever the precondition of [report] holds, the relation has a
    result, and every result it has meets the contract. *)
Theorem report_rel_meets :
  forall (ge : Senv.t)
         (w : ext_spec_type (@OK_spec Espec) report_ef) ge_s tys args z jm0,
    ext_spec_pre (@JE_spec _ (@OK_spec Espec)) report_ef w ge_s tys args z jm0 ->
    (exists t v m', report_rel ge args (m_dry jm0) t v m') /\
    (forall t v m', report_rel ge args (m_dry jm0) t v m' ->
       m' = m_dry jm0 /\
       forall jm, @rebuilt Espec jm0 jm z -> m_dry jm = m' ->
         ext_spec_post (@JE_spec _ (@OK_spec Espec)) report_ef w ge_s AST.Xvoid
           (Some v) z jm).
Proof.
  intros ge w ge_s tys args z jm0 P. split.
  - destruct (@add_funspecs_ext_spec (ext_link_prog prog) unit
                (@OK_spec NullExtension.Espec) Gprog "report"%string
                _ _ _ _ _ _ _ Gprog_norepeat report_in w)
      as (fr & t & Hpre & _).
    destruct (Hpre _ _ _ _ _ P) as (_ & phi0 & phi1 & J & HP & _ & _).
    destruct t as (ts & (((((sh & status) & out) & n) & p) & gv)). simpl in HP.
    unfold PROPx, PARAMSx, GLOBALSx, LOCALx, SEPx, argsassert2assert, local, lift1
      in HP.
    simpl in HP. unfold_lift in HP. simpl in HP.
    destruct HP as [_ [Ea [_ HS]]].
    assert (Ea' : args = [Vint (Int.repr status); p; Vlong (Int64.repr n)])
      by exact Ea.
    subst args.
    (* the first argument is a pointer: bytes are held there *)
    destruct HS as (pa & pb & _ & _ & Hb).
    destruct Hb as (pd & pm & _ & Hd & _).
    assert (Pp : isptr p).
    { destruct (data_at_local_facts sh (tarray tuchar n)
                  (map Vint (map Int.repr out)) p) as [LF].
      apply LF in Hd. destruct Hd as [(Hp & _) _]. exact Hp. }
    destruct p; try contradiction.
    exists [Event_syscall "report"
              [EVint (Int.repr status); EVlong (Int64.repr n)] (EVint Int.zero)],
           Vundef, (m_dry jm0).
    eexists _, _, _, _, Int.zero. auto.
  - intros t v m' (st & b & ofs & n & x & _ & _ & _ & ->).
    split; [reflexivity |].
    intros jm RB E. eapply report_can_hold; eauto.
Qed.

(** ** A model of [report], in bytes

    It is handed an answer, a pointer and a length, and it changes no
    memory.  Nothing is said of what it answers or of what it emits. *)
Definition model_report (args : list val) (m : mem) (v : val) (m' : mem) : Prop :=
  exists st b ofs n, args = [Vint st; Vptr b ofs; Vlong n] /\ m' = m.

(** The model meets the contract: in the shape of
    [MemsetModel.model_memset_meets]. *)
Theorem model_report_meets :
  forall (w : ext_spec_type (@OK_spec Espec) report_ef) ge_s tys args z jm0,
    ext_spec_pre (@JE_spec _ (@OK_spec Espec)) report_ef w ge_s tys args z jm0 ->
    (exists v m', model_report args (m_dry jm0) v m') /\
    forall v m', model_report args (m_dry jm0) v m' ->
      VST.veric.SequentialClight.mem_evolve (m_dry jm0) m' /\
      forall jm, @rebuilt Espec jm0 jm z -> m_dry jm = m' ->
        ext_spec_post (@JE_spec _ (@OK_spec Espec)) report_ef w ge_s AST.Xvoid
          (Some v) z jm.
Proof.
  intros w ge_s tys args z jm0 P.
  destruct (report_rel_meets (Genv.globalenv prog) w ge_s tys args z jm0 P)
    as ((t & v0 & m0 & (st & b & ofs & n & x & Ea & _)) & _).
  split.
  - exists Vundef, (m_dry jm0). exists st, b, ofs, n. auto.
  - intros v m' (st' & b' & ofs' & n' & _ & ->).
    split; [apply VST.veric.SequentialClight.mem_evolve_refl |].
    intros jm RB E. eapply report_can_hold; eauto.
Qed.
