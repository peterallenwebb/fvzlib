(** * [inflateStateCheck] and the three reset functions, proven

    Each against the contract drafted for it in [InitContracts.v], and
    against the function as clightgen gives it: none of the four has a
    jump or a copy of a structure.

    - [inflateStateCheck], with two shares.  The proof is that of
      [spikes/inflatestep], line for line.
    - [inflateResetKeep], [inflateReset] and [inflateReset2], each for
      its one path: a raw stream, and no window.

    Each is proven against the list of all the contracts of the init
    side, [Gprog_init], for any token. *)
Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import InitContracts StateWhole.

(* One step, with the statements before it taken out of their brackets. *)
Ltac fwd := repeat apply seq_assoc1; forward.

Section TOKEN.
Variable token : val -> Z -> mpred.

Definition Gprog_init : funspecs :=
  [inflateStateCheck_shares_spec; inflateResetKeep_spec; inflateReset_spec;
   inflateReset2_spec; memset_spec; zcalloc_spec token; zcfree_spec token;
   inflateInit2__spec token].

Lemma body_inflateStateCheck_shares :
  semax_body Vprog Gprog_init f_inflateStateCheck inflateStateCheck_shares_spec.
Proof.
  start_function.
  assert_PROP (isptr strm /\ isptr state /\ isptr zalloc /\ isptr zfree) as PTR
    by entailer!.
  destruct PTR as (Pstrm & Pstate & Palloc & Pfree).
  branch; [ not_null_test | null_absurd | ].
  step. forward.
  holds _t'1 (Vint (Int.repr 0))
    ltac:(clear - Palloc; destruct zalloc; try contradiction; reflexivity).
  branch; [ absurd | ].
  step. forward.
  holds _t'2 (Vint (Int.repr 0))
    ltac:(clear - Pfree; destruct zfree; try contradiction; reflexivity).
  branch; [ absurd | ].
  step. step.
  branch; [ not_null_test | null_absurd | ].
  step.
  forward; [ entailer!; apply denote_tc_test_eq_split; owned strm | ].
  assert (Same : force_val
                (sem_cast tint tbool
                   (eval_binop Cop.One (tptr tstream)
                      (tptr tstream) strm strm)) = Vint (Int.repr 0)).
  { clear - Pstrm. destruct strm; try contradiction. simpl.
    unfold sem_cmp_pp. simpl.
    destruct (eq_block b b); [ | congruence ].
    rewrite Ptrofs.eq_true. reflexivity. }
  rewrite Same. clear Same.
  branch; [ absurd | ].
  step. forward.
  holds _t'4 (Vint (Int.repr 0)) ltac:(in_range).
  branch; [ absurd | ].
  step. forward.
  holds _t'5 (Vint (Int.repr 0)) ltac:(in_range).
  branch; [ absurd | ].
  forward.
Qed.

Lemma body_inflateResetKeep :
  semax_body Vprog Gprog_init f_inflateResetKeep inflateResetKeep_spec.
Proof.
  start_function.
  forward_call (strm, shs, sht, state, zalloc, zfree, nin, mode).
  forward_if; [ exfalso; try contradiction; try congruence; try discriminate |].
  repeat forward.
  branch; [ exfalso; try contradiction; try congruence; try discriminate |].
  repeat forward.
  assert_PROP (field_compatible tstate [StructField _strm] state) as F1
    by entailer!.
  apply compatible_whole in F1.
  rewrite (codes_of_offset state F1).
  change nullval with (Vlong (Int64.repr 0)).
  cancel.
Qed.

Lemma body_inflateReset :
  semax_body Vprog Gprog_init f_inflateReset inflateReset_spec.
Proof.
  start_function.
  forward_call (strm, shs, sht, state, zalloc, zfree, nin, mode).
  forward_if; [ exfalso; try contradiction; try congruence; try discriminate |].
  repeat forward.
  branch; [ exfalso; try contradiction; try congruence; try discriminate |].
  repeat forward.
  forward_call (strm, shs, sht, state, zalloc, zfree, nin, mode).
  forward.
  cancel.
Qed.

Lemma body_inflateReset2 :
  semax_body Vprog Gprog_init f_inflateReset2 inflateReset2_spec.
Proof.
  start_function.
  forward_call (strm, shs, sht, state, zalloc, zfree, nin, mode).
  forward_if; [ exfalso; try contradiction; try congruence; try discriminate |].
  repeat forward.
  branch; [ | exfalso; clear - H0 H2; lia ].
  branch; [ exfalso; change (Int.signed (Int.neg (Int.repr 15))) with (-15) in *;
            clear - H0 H3; lia |].
  forward.
  forward.
  { entailer!. rewrite Int.signed_zero. clear - H0. rep_lia. }
  rewrite Int.neg_repr, Z.opp_involutive.
  branch; [ | exfalso; clear - H0 H4;
              apply (f_equal Int.unsigned) in H4;
              rewrite Int.unsigned_repr in H4 by rep_lia;
              rewrite Int.unsigned_zero in H4; lia ].
  branch; [ exfalso; clear - H0 H5; lia |].
  forward. forward.
  branch; [ exfalso; clear - H0 H6; destruct (zlt 15 w); [lia | discriminate] |].
  forward.
  branch; [ exfalso; discriminate |].
  forward.
  branch; [ exfalso; apply H8'; reflexivity |].
  repeat forward.
  forward_call (strm, shs, sht, state, zalloc, zfree, nin, mode, w).
  forward.
  cancel.
Qed.
End TOKEN.
