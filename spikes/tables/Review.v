(** Three small results from the collaborator's reviews, kept.

    `literal_invalid_after_eob_guard`: for literals and lengths, where
    the list has a code for the end of a block, as inflate requires
    before it calls, the model refuses exactly where the
    specification's check of a literal code does.

    `generated_lenfix_exact`: zlib's fixed table for literals and
    lengths, as its generator writes it, is the model's table with one
    change, the one the generator makes: the operation of the four
    entries for the symbols 286 and 287 is 64.

    `empty_code_lengths`: a code-length list of no codes gives a table
    whose every entry reads as a bad code, where the specification's
    reader says Bad.

    The proofs are the collaborator's, from the reviews of 2026-12-29
    and 2026-12-30, as given. *)
From Stdlib Require Import List Bool ZArith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateZlib DeflateZlibFacts.
Require Import Table Checks Inffixed.
Import ListNotations.
Local Open Scope nat_scope.

(** At the LENS call site the block must already have an EOB symbol.
    This addresses Invalid only. Not_enough is a separate question. *)
Theorem literal_invalid_after_eob_guard lens bits :
  Forall (fun l => l <= 15) lens ->
  nth 256 lens 0 <> 0 ->
  (inflate_table LENS lens bits = Invalid <->
   check_literal_code zlib_checks lens = false).
Proof.
  intros F G.
  rewrite (refuses_as_zlib_checks LENS lens bits ltac:(discriminate) F).
  assert (A : no_codesb lens = false).
  { destruct (no_codesb lens) eqn:H; [|reflexivity].
    exfalso. apply no_codesb_ok in H. apply G.
    destruct (Nat.lt_ge_cases 256 (length lens)) as [I|I].
    - unfold no_codes in H. rewrite Forall_forall in H. now apply H, nth_In.
    - now apply nth_overflow. }
  change (fullb 15 lens || single_codeb lens || no_codesb lens = false <->
          fullb 15 lens || end_onlyb lens = false).
  unfold end_onlyb. rewrite A, orb_false_r.
  destruct (single_codeb lens) eqn:S.
  - apply single_codeb_ok in S. destruct S as [n [H Hn]].
    assert (n = 256) by (destruct (Nat.eq_dec n 256); [assumption|exfalso; apply G,Hn; lia]).
    subst n. now rewrite H.
  - reflexivity.
Qed.

(** The default fixed table is emitted with an explicit op override
    in the generator at inftrees.c lines 405-406. *)
Definition emit (i : nat) (e : option entry) : option entry :=
  match e with
  | None => None
  | Some (op,b,v) =>
      Some ((if Nat.eqb (Nat.land i 127) 99 then 64%Z else op), b, v)
  end.

Theorem generated_lenfix_exact :
  exists t, inflate_table LENS fixed_litlen 9 = Built t 9 /\
    length t = 512 /\
    map (fun p => emit (fst p) (snd p)) (combine (seq 0 512) t)
      = map Some lenfix.
Proof.
  eexists. split; [vm_compute; reflexivity|]. vm_compute. split; reflexivity.
Qed.

(** Distinguish the CODELENS use of a zero-valued entry from the
    interpretation of an invalid length or distance marker. *)
Example empty_code_lengths :
  let lens := repeat 0 19 in
  exists t, inflate_table CODES lens 7 = Built t 1 /\
    look t 1 [] = More /\
    (forall b, look t 1 [b] = Found (64,1,0)%Z 1 []) /\
    read_symbol (code_table lens) [] = Bad.
Proof.
  cbv zeta. eexists. split; [vm_compute; reflexivity|].
  split; [reflexivity|]. split; [intros []; reflexivity|vm_compute; reflexivity].
Qed.
