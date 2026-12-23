(** * The ghost state of the outside world, around a call

    VST keeps one piece of ghost state for the world outside the
    program.  After an outside call it sets that piece anew, whatever
    the memory before the call held of it.  A precondition says only
    that what was held is compatible with the world's state:
    [ext_compat].

    [ext_compat_join_sub]: what is compatible is a part of the whole
    piece.  So whatever the frame of a call held of it can be made up
    to the whole after the call, and the hypothesis about outside
    functions does not ask the impossible of a memory whose ghost state
    is not the usual one. *)

Require Import VST.veric.juicy_base.
Require Import VST.veric.ghosts VST.veric.ghost_PCM VST.veric.own.
Require Import VST.veric.semax.

(** What the frame of a call holds of the outside world's ghost state is
    always a part of that state as it is after the call. *)
Lemma ext_compat_join_sub {Z} (z : Z) (g : ghost) :
  joins g (Some (ext_ref z, NoneP) :: nil) ->
  join_sub g (Some (ext_ghost z, NoneP) :: tl g).
Proof.
  intros [c J]. destruct g as [| h t].
  - exists (Some (ext_ghost z, NoneP) :: nil). simpl. constructor.
  - simpl tl. inv J. clear H5.
    destruct h as [[ge pp] |].
    + inv H4.
      match goal with H : join (ge, pp) _ _ |- _ => destruct H as [J1 J2] end.
      simpl in J1, J2.
      inv J1.
      apply Eqdep.EqdepTheory.inj_pair2 in H2. subst b0.
      destruct a1 as (pa, ra). destruct c0 as (pc, rc).
      destruct H1 as [Jp Jr]. simpl in Jp, Jr.
      destruct vc as [Vp Vr]. simpl in Vp, Vr.
      assert (ra = None /\ rc = Some (Some z)) as [-> ->].
      { inv Jr; auto. match goal with H : join _ _ _ |- _ => inv H end. }
      assert (pc = pa) as ->.
      { destruct pa as [[sh v] |], pc as [[shc vc] |]; simpl in Jp;
          try contradiction; congruence. }
      destruct Vr as [x Jx].
      assert (Vx : @valid (ext_PCM Z) (x, None)).
      { split; simpl; auto.
        destruct pa as [[sh v] |], x as [[sh2 v2] |]; simpl; auto;
          pose proof Jx as E; hnf in E.
        - decompose [and] E. assumption.
        - inversion E. apply Share.nontrivial. }
      assert (pp = NoneP) as -> by (pose proof J2 as E2; hnf in E2; tauto).
      exists (Some (existT (fun g : Ghost => {a : @G g | @valid g a}) (ext_PCM Z)
                      (exist (fun a : @G (ext_PCM Z) => @valid (ext_PCM Z) a)
                         (x, None) Vx), NoneP) :: nil).
      constructor; [| constructor].
      constructor. split; simpl; [| constructor; auto].
      constructor. split; simpl; [exact Jx | constructor].
    + exists (Some (ext_ghost z, NoneP) :: nil). constructor; constructor.
Qed.
