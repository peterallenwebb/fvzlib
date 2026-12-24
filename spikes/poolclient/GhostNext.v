(** * The outside world's state, changed by a call

    The outside world's state, changed by a call.

    Before a call one part of memory holds the whole of the outside
    world's state, [k].  After it VST sets that state anew, to [z'].
    [ghost_update]: the part that held [k] can hold [z'], beside the
    same frame.  The frame holds nothing of the state, because the
    part holds it all. *)
Require Import VST.veric.juicy_base.
Require Import VST.veric.ghosts VST.veric.ghost_PCM VST.veric.own.
Require Import VST.veric.semax VST.veric.juicy_extspec.

(** Of the raw values. *)
Lemma raw_whole {Z} (k : Z) (x a0 : @G (ext_PCM Z)) :
  @join _ (@Join_G (ext_PCM Z)) (Some (Tsh, Some k), None) x a0 ->
  fst a0 = Some (Tsh, Some k).
Proof.
  destruct x as (px, rx), a0 as (p0, r0). intros [Jp Jr]. simpl in Jp, Jr |- *.
  destruct px as [[shx vx] |], p0 as [[sh0 v0] |]; hnf in Jp; try contradiction.
  - destruct Jp as (N1 & Nb & Js & Jv). exfalso. apply Nb.
    destruct Js as [Glb Lub].
    pose proof (Share.glb_top shx) as T. rewrite Share.glb_commute in T.
    unfold Tsh in Glb. congruence.
  - exact (f_equal Some Jp).
Qed.

Lemma raw_frame {Z} (k z z' : Z) r0 (b ag c : @G (ext_PCM Z)) :
  @join _ (@Join_G (ext_PCM Z)) (Some (Tsh, Some k), r0) b ag ->
  @join _ (@Join_G (ext_PCM Z)) ag (None, Some (Some z)) c ->
  @join _ (@Join_G (ext_PCM Z)) (Some (Tsh, Some z'), None) b
    (Some (Tsh, Some z'), None).
Proof.
  destruct b as (pb, rb), ag as (pg, rg), c as (pc, rc).
  intros [Jp Jr] [Jp2 Jr2]. simpl in Jp, Jr, Jp2, Jr2.
  assert (rg = None) as ->.
  { inv Jr2; auto. match goal with H : join _ _ _ |- _ => inv H end. }
  assert (rb = None) as -> by (inv Jr; auto).
  assert (pb = None) as ->.
  { destruct pb as [[shb vb] |]; auto.
    destruct pg as [[shg vg] |]; hnf in Jp; try contradiction.
    destruct Jp as (N1 & Nb & Js & Jv). exfalso. apply Nb.
    destruct Js as [Glb Lub].
    pose proof (Share.glb_top shb) as T. rewrite Share.glb_commute in T.
    unfold Tsh in Glb. congruence. }
  split; simpl; [hnf; reflexivity | constructor].
Qed.

(** Of the first piece of ghost state. *)
Lemma head_frame {Z} (k z z' : Z) vk
    (h0 h1 hg hx c : option ({g : Ghost & {a : @G g | @valid g a}} * preds)) :
  join (Some (existT (fun g : Ghost => {a : @G g | @valid g a}) (ext_PCM Z)
                (exist (fun a : @G (ext_PCM Z) => @valid (ext_PCM Z) a)
                   (Some (Tsh, Some k), None) vk), NoneP)) hx h0 ->
  join h0 h1 hg ->
  join hg (Some (ext_ref z, NoneP)) c ->
  join (Some (ext_ghost z', NoneP)) h1 (Some (ext_ghost z', NoneP)).
Proof.
  intros Jx J01 Jc.
  destruct h1 as [[e1 p1] |]; [| constructor].
  assert (H0 : exists r0 v0,
             h0 = Some (existT (fun g : Ghost => {a : @G g | @valid g a}) (ext_PCM Z)
                          (exist (fun a : @G (ext_PCM Z) => @valid (ext_PCM Z) a)
                             (Some (Tsh, Some k), r0) v0), NoneP)).
  { inv Jx.
    - do 2 eexists. reflexivity.
    - match goal with
      | H : join (_, NoneP) ?x ?y |- _ =>
          destruct x as (ex, px); destruct y as (e0, p0); destruct H as [Je Jp]
      end.
      simpl in Je, Jp. inv Je.
      repeat match goal with
             | H : existT _ _ _ = existT _ _ _ |- _ =>
                 apply Eqdep.EqdepTheory.inj_pair2 in H; subst
             end.
      match goal with
      | H : join (Some (Tsh, Some k), None) _ ?c0 |- _ =>
          pose proof (raw_whole _ _ _ H) as F; destruct c0 as (pc0, rc0);
          simpl in F; subst pc0
      end.
      assert (p0 = NoneP) as -> by (hnf in Jp; destruct Jp; congruence).
      do 2 eexists. reflexivity. }
  destruct H0 as (r0 & v0 & ->).
  inv J01.
  match goal with
  | H : join (_, NoneP) (e1, p1) ?y |- _ =>
      destruct y as (eg, pg); destruct H as [Je Jp]
  end.
  simpl in Je, Jp.
  inv Jc.
  match goal with
  | H : join (eg, pg) (ext_ref z, NoneP) ?y |- _ =>
      destruct y as (ec, pc); destruct H as [Je2 Jp2]
  end.
  simpl in Je2, Jp2.
  assert (p1 = NoneP) as -> by (hnf in Jp; destruct Jp; congruence).
  inv Je.
  repeat match goal with
             | H : existT _ _ _ = existT _ _ _ |- _ =>
                 apply Eqdep.EqdepTheory.inj_pair2 in H; subst
             end.
  unfold ext_ref in Je2. inv Je2.
  repeat match goal with
             | H : existT _ _ _ = existT _ _ _ |- _ =>
                 apply Eqdep.EqdepTheory.inj_pair2 in H; subst
             end.
  constructor. split; simpl; [| hnf; auto].
  constructor. eapply raw_frame; eassumption.
Qed.

(** Of the whole ghost state. *)
Lemma ghost_update {Z} (k z z' : Z) vk (g0 g1 g : ghost) :
  join g0 g1 g ->
  join_sub (Some (existT (fun g : Ghost => {a : @G g | @valid g a}) (ext_PCM Z)
                    (exist (fun a : @G (ext_PCM Z) => @valid (ext_PCM Z) a)
                       (Some (Tsh, Some k), None) vk), NoneP) :: nil) g0 ->
  joins g (Some (ext_ref z, NoneP) :: nil) ->
  join (Some (ext_ghost z', NoneP) :: tl g0) g1
       (Some (ext_ghost z', NoneP) :: tl g).
Proof.
  intros J [x Jx] [c Jc].
  assert (H0 : exists h0 t0 hx,
             g0 = h0 :: t0 /\
             join (Some (existT (fun g : Ghost => {a : @G g | @valid g a}) (ext_PCM Z)
                           (exist (fun a : @G (ext_PCM Z) => @valid (ext_PCM Z) a)
                              (Some (Tsh, Some k), None) vk), NoneP)) hx h0).
  { inv Jx.
    - do 2 eexists. exists None. split; [reflexivity | constructor].
    - do 3 eexists. split; [reflexivity | eassumption]. }
  destruct H0 as (h0 & t0 & hx & -> & Jh). simpl tl.
  inv J.
  - constructor.
  - simpl tl. constructor; [| assumption].
    inv Jc.
    eapply head_frame; eassumption.
Qed.
