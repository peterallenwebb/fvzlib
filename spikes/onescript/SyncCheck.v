(** * [syncsearch]: checks beside the proofs *)

Require Import VST.floyd.proofauto.
From fvzlib.proofs.lib Require Import Ticks TickLogic Guard.
Require Import inflate_clight SyncModel SyncSpec.

(** The guard transformation puts nothing into [syncsearch]: its
    arithmetic is unsigned.  So the form with guards is the function as
    it is. *)
Example no_guard : guard_function f_syncsearch = Some f_syncsearch.
Proof. reflexivity. Qed.

(** ** The two contracts are two forms of one *)

Ltac ticked_form c cost :=
  let d := eval hnf in c in
  match d with
  | (_, NDmk_funspec ?sig ?cc ?A ?P ?Q) =>
      exact (with_ticks sig cc A cost P Q)
  end.

Definition syncsearch_generated : funspec :=
  ltac:(ticked_form syncsearch_spec
          (fun w : val * share * Z * share * list byte * val =>
             let '(_, _, _, _, bs, _) := w in syncsearch_cost (Zlength bs))).

Lemma syncsearch_two_forms :
  two_forms ([tptr tuint; tptr tuchar; tuint], tuint) cc_default
    (val * share * Z * share * list byte * val)
    (fun w => let '(_, _, _, _, bs, _) := w in syncsearch_cost (Zlength bs))
    (snd syncsearch_spec) syncsearch_generated.
Proof. eexists. eexists. split; reflexivity. Qed.

Ltac pick_used :=
  match goal with |- ?L |-- _ =>
    match L with context [ticks _ (_ - ?u)] => Exists u end end.
Ltac open_right := repeat first [ rewrite exp_sepcon1 | rewrite exp_andp2 ].

Lemma syncsearch_ticked_gives_generated :
  funspec_sub (snd syncsearch_ticked_spec) syncsearch_generated.
Proof.
  unfold syncsearch_generated, with_ticks.
  do_funspec_sub. destruct w as [[[[[[[have shh] got] sh] bs] buf] gv] t].
  Exists (have, shh, got, sh, bs, buf, gv, t) emp. simpl. entailer!.
  intros ? ? ?; open_right; pick_used; entailer!.
Qed.

Lemma syncsearch_generated_gives_ticked :
  funspec_sub syncsearch_generated (snd syncsearch_ticked_spec).
Proof.
  unfold syncsearch_generated, with_ticks.
  do_funspec_sub. destruct w as [[[[[[[have shh] got] sh] bs] buf] gv] t].
  Exists (have, shh, got, sh, bs, buf, gv, t) emp. simpl. entailer!.
  intros ? ? ?; open_right; pick_used; entailer!.
Qed.
