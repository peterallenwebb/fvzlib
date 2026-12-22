(** * The client with its jumps removed and its copies split, and the
      contracts

    [split_prog] is the client program with [inflate] replaced by
    [f_inflate_split].  It is what the two transformations compute:
    [split_prog_is_both].

    Six functions are given a contract.  [inflate] has the stored-block
    contract of [spikes/storedblocks].  [inflateStateCheck] has the one
    of [spikes/inflatestep].  [memcpy] has the assumed one of
    [spikes/storedcopy].  The two functions the stream is given for
    memory have contracts that can never be used.  And [main].

    Every other function of the program is given none here.  VST then
    gives it a contract that can never be used. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.extcall_lemmas.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy StoredCopy Blocks StoredBlocks.
Require Import inflate_clight.
Require Import Pieces State JoinBlocks.
Require client_clight Whole.

(** ** The program *)
Ltac swap_inflate l :=
  lazymatch l with
  | (?id, Gfun (Internal client_clight.f_inflate)) :: ?rest =>
      constr:((id, Gfun (Internal f_inflate_split)) :: rest)
  | ?d :: ?rest => let r := swap_inflate rest in constr:(d :: r)
  end.

Definition split_definitions : list (ident * globdef Clight.fundef type) :=
  ltac:(let l := eval unfold client_clight.global_definitions
                 in client_clight.global_definitions in
        let r := swap_inflate l in exact r).

Definition split_prog : Clight.program :=
  Clightdefs.mkprogram client_clight.composites split_definitions
    client_clight.public_idents client_clight._main Logic.I.

Example split_prog_is_both : Whole.both = Some split_prog.
Proof. vm_compute. reflexivity. Qed.

(** ** Contracts *)
Definition no_alloc_spec : ident * funspec :=
  (client_clight._no_alloc, any_alloc).
Definition no_free_spec : ident * funspec :=
  (client_clight._no_free, any_free).

Definition main_spec : ident * funspec :=
 DECLARE client_clight._main
  WITH gv : globals
  PRE [] main_pre split_prog tt gv
  POST [ tint ]
    PROP () RETURN (Vint (Int.repr 1)) SEP (TT).

Definition Gwhole : funspecs :=
  ltac:(with_library split_prog
          [memcpy_spec; inflateStateCheck_spec; inflate_stored_blocks_spec;
           no_alloc_spec; no_free_spec; main_spec]).

Definition Vwhole : varspecs. mk_varspecs split_prog. Defined.

Example Vwhole_same : Vwhole = Vprog.
Proof. reflexivity. Qed.

(** ** The functions *)

(** A function whose contract can never be used: no step is taken in
    its body. *)
Ltac never_used :=
  split3; [reflexivity | reflexivity |];
  intros Espec ts x;
  eapply semax_pre; [| apply semax_ff];
  intro rho; unfold close_precondition, PROPx; simpl; normalize.

Lemma body_no_alloc :
  semax_body Vwhole Gwhole client_clight.f_no_alloc no_alloc_spec.
Proof. never_used. Qed.

Lemma body_no_free :
  semax_body Vwhole Gwhole client_clight.f_no_free no_free_spec.
Proof. never_used. Qed.
