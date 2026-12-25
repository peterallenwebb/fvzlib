(** * An outside function that answers one byte, in the bytes of memory

    [next] takes nothing and changes no memory.  It answers a
    byte, 0 to 255, or -1.  Which, is not said.  The shape is that of
    [RCanHold.report_can_hold] of [spikes/poolclient]. *)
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

Definition next_ef : external_function :=
  EF_external "next" (mksignature nil AST.Xint cc_default).

(** The model, in CompCert's words alone. *)
Definition model_next (args : list val) (m : mem) (v : val) (m' : mem) : Prop :=
  args = nil /\ m' = m /\ exists c : Z, -1 <= c <= 255 /\ v = Vint (Int.repr c).

Section CS.
Context {cs : compspecs}.

(** The contract.  [has_ext tt] is VST's token for the outside world;
    here it says nothing, and is carried so that memory can be rebuilt
    after the call. *)
Definition next_funspec : funspec :=
  WITH u : unit
  PRE [ ]
    PROP () PARAMS () SEP (has_ext tt)
  POST [ tint ]
    EX c : Z,
    PROP (-1 <= c <= 255) RETURN (Vint (Int.repr c)) SEP (has_ext tt).

Section PROGRAM.
Variables (ext_link : Strings.String.string -> ident) (fs : funspecs).
Hypothesis NR : funspecs_norepeat fs.
Hypothesis Hin : In (ext_link "next"%string, next_funspec) fs.

Local Notation Es := (add_funspecs NullExtension.Espec ext_link fs).

Theorem model_next_meets :
  forall (w : ext_spec_type (@OK_spec Es) next_ef) ge_s tys args z jm0,
    ext_spec_pre (@JE_spec _ (@OK_spec Es)) next_ef w ge_s tys args z jm0 ->
    (exists v m', model_next args (m_dry jm0) v m') /\
    forall v m', model_next args (m_dry jm0) v m' ->
      VST.veric.SequentialClight.mem_evolve (m_dry jm0) m' /\
      forall jm, @rebuilt Es jm0 jm z -> m_dry jm = m' ->
        ext_spec_post (@JE_spec _ (@OK_spec Es)) next_ef w
          ge_s AST.Xint (Some v) z jm.
Proof.
  intros w ge_s tys args z jm0 Hp0.
  destruct (@add_funspecs_ext_spec ext_link unit (@OK_spec NullExtension.Espec)
              fs "next"%string _ _ _ _ _ _ _ NR Hin w)
    as (fr & t & Hpre & Hpost).
  destruct (Hpre _ _ _ _ _ Hp0) as (Hty & phi0 & phi1 & J & HP & Nec & EC).
  clear Hpre.
  specialize (Hpost ge_s AST.Xint).
  destruct t as (ts & u). simpl in HP, Hpost.
  unfold PROPx, PARAMSx, GLOBALSx, LOCALx, SEPx, argsassert2assert, local, lift1 in HP.
  simpl in HP. unfold_lift in HP. simpl in HP.
  destruct HP as [_ [Eargs [_ HS]]].
  assert (Ea : args = nil) by exact Eargs. clear Eargs. subst args.
  rewrite VST.msl.seplog.sepcon_emp in HS.
  split.
  - exists (Vint (Int.repr 0)), (m_dry jm0).
    split; [reflexivity |]. split; [reflexivity |].
    exists 0. split; [lia | reflexivity].
  - intros v m' (_ & -> & c & Rc & ->).
    split; [apply VST.veric.SequentialClight.mem_evolve_refl |].
    intros jm RB E.
    destruct z.
    destruct (@rebuilt_after_nothing_next Es jm0 jm tt tt tt phi0 phi1
                RB E J EC HS) as (q0 & Jq & Hq).
    apply Hpost. exists q0, (age_to (level jm) phi1).
    split; [exact Jq |].
    split; [| eapply ageable.necR_trans; [exact Nec | apply age_to_necR]].
    exists c.
    unfold PROPx, LOCALx, SEPx, local, lift1. simpl. unfold_lift. simpl.
    split; [split; [exact Rc | exact I] |].
    split; [split; [split; [reflexivity | discriminate] | exact I] |].
    rewrite VST.msl.seplog.sepcon_emp. exact Hq.
Qed.
End PROGRAM.
End CS.
