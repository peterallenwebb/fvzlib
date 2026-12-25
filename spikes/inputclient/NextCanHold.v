(** * The hypothesis about [next] can hold

    A relation with CompCert's ten properties that does what
    [model_next] does, and that reads: the byte it answers is the value
    its one event carries, so every answer the model allows is one the
    relation gives.  The proofs are those of [RCanHold.report_rel_ok]
    of [spikes/poolclient]. *)
Require Import VST.floyd.proofauto.
Require Import compcert.common.Events.
Require Import CanHold.
Require Import NextModel.

Definition clamp (x : int) : int :=
  if Int.ltu x (Int.repr 256) then x else Int.mone.

Definition next_sem (ge : Senv.t) (args : list val) (m : mem) (t : trace)
    (v : val) (m' : mem) : Prop :=
  exists x : int,
    args = nil /\
    t = Event_syscall "next" nil (EVint x) :: nil /\
    v = Vint (clamp x) /\ m' = m.

Lemma next_sem_ok : extcall_properties next_sem (ef_sig next_ef).
Proof.
  constructor.
  - intros ge vargs m1 t vres m2 (x & -> & -> & -> & ->). exact I.
  - intros ge1 ge2 vargs m1 t vres m2 _ H. exact H.
  - intros ge vargs m1 t vres m2 b0 (x & -> & -> & -> & ->) V. exact V.
  - intros ge vargs m1 t vres m2 b0 ofs0 p (x & -> & -> & -> & ->) V P. exact P.
  - intros ge vargs m1 t vres m2 b0 ofs0 n0 bytes (x & -> & -> & -> & ->) V L0 NW.
    exact L0.
  - intros ge vargs m1 t vres m2 m1' vargs' (x & -> & -> & -> & ->) EXT LD.
    inversion LD; subst.
    exists (Vint (clamp x)), m1'.
    split; [exists x; auto |].
    split; [constructor |]. split; [exact EXT |].
    apply Mem.unchanged_on_refl.
  - intros ge1 ge2 vargs m1 t vres m2 f m1' vargs' SI
      (x & -> & -> & -> & ->) MI VI.
    inversion VI; subst.
    exists f, (Vint (clamp x)), m1'.
    split; [exists x; auto |].
    split; [constructor |]. split; [exact MI |].
    split; [apply Mem.unchanged_on_refl |].
    split; [apply Mem.unchanged_on_refl |].
    split; [apply inject_incr_refl | red; intros; congruence].
  - intros ge vargs m t vres m' (x & -> & -> & -> & ->). simpl. lia.
  - (* receptive: any other value could have come *)
    intros ge vargs m t1 vres1 m1 t2 (x & -> & -> & -> & ->) MT.
    inversion MT as [| id args res1 res2 V1 V2 Ty | | |]; subst.
    destruct res2 as [y | | | |]; simpl in Ty; try discriminate Ty.
    exists (Vint (clamp y)), m. exists y. auto.
  - intros ge vargs m t1 vres1 m1 t2 vres2 m2
      (x & -> & -> & -> & ->) (y & _ & -> & -> & ->).
    split.
    + apply match_traces_syscall; simpl; auto.
    + intros Et. inversion Et; subst. split; reflexivity.
Qed.

Lemma clamp_is (x : int) :
  exists c : Z, -1 <= c <= 255 /\ clamp x = Int.repr c.
Proof.
  unfold clamp. destruct (Int.ltu x (Int.repr 256)) eqn:E.
  - apply ltu_inv in E. rewrite Int.unsigned_repr in E by rep_lia.
    pose proof (Int.unsigned_range x).
    exists (Int.unsigned x). split; [lia |]. rewrite Int.repr_unsigned. reflexivity.
  - exists (-1). split; [lia | reflexivity].
Qed.

Lemma next_sem_behaves : does_as next_sem model_next.
Proof.
  intros ge args m.
  intros (v & m' & -> & -> & c & Rc & ->). split.
  - exists (Event_syscall "next" nil (EVint Int.zero) :: nil),
           (Vint (clamp Int.zero)), m.
    exists Int.zero. auto.
  - intros t v1 m1 (x & _ & -> & -> & ->).
    split; [reflexivity |]. split; [reflexivity |].
    destruct (clamp_is x) as (c' & R' & ->). exists c'. auto.
Qed.

(** Every answer the model allows is one the relation gives: any byte,
    and the end. *)
Lemma next_sem_reads (ge : Senv.t) (m : mem) (c : Z) :
  -1 <= c <= 255 ->
  exists t, next_sem ge nil m t (Vint (Int.repr c)) m.
Proof.
  intro Rc.
  exists (Event_syscall "next" nil (EVint (Int.repr c)) :: nil).
  exists (Int.repr c). split; [reflexivity |]. split; [reflexivity |].
  split; [| reflexivity]. f_equal. unfold clamp.
  destruct (Z.eq_dec c (-1)) as [-> | N].
  - reflexivity.
  - unfold Int.ltu. rewrite !Int.unsigned_repr by rep_lia.
    rewrite zlt_true by lia. reflexivity.
Qed.

(** ** One choice for every name at once

    CompCert's two parameters give a relation to every name and
    signature.  Here is such a choice, with the ten properties at every
    name, under which the hypothesis about [next] holds and [next]
    reads.  At every other name it is the relation with no result. *)
Definition a_semantics (name : String.string) (sg : signature) : extcall_sem :=
  if external_function_eq (EF_external name sg) next_ef then next_sem
  else none_sem.

Theorem a_semantics_exists :
  exists sems : String.string -> signature -> extcall_sem,
    (forall name sg, extcall_properties (sems name sg) sg) /\
    does_as (sems "next"%string (ef_sig next_ef)) model_next /\
    (forall (ge : Senv.t) m c, -1 <= c <= 255 ->
       exists t, sems "next"%string (ef_sig next_ef) ge nil m t
                   (Vint (Int.repr c)) m).
Proof.
  exists a_semantics.
  split.
  { intros name sg. unfold a_semantics.
    destruct (external_function_eq (EF_external name sg) next_ef) as [E | _];
      [inversion E; apply next_sem_ok | apply none_sem_ok]. }
  unfold a_semantics.
  destruct (external_function_eq (EF_external "next" (ef_sig next_ef)) next_ef)
    as [_ | N]; [| exfalso; apply N; reflexivity].
  split; [exact next_sem_behaves |].
  intros ge m c Rc. apply next_sem_reads. exact Rc.
Qed.
