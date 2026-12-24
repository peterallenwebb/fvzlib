(** * Drafts: the client, its contract, and the statement to be proven

    **Nothing here is proven** but what is marked "computed". *)
Require Import VST.floyd.proofauto.
From compcert Require Import Smallstep Behaviors Globalenvs.
From fvzlib.proofs.lib Require Import Executions Soundness.
From fvzlib.proofs.lib Require Reach.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.
Require client_clight Whole.
Require Import InitContracts.
From fvzlib.proofs.lib Require Import OutsideSound.

(** ** The program

    The client with [inflate] replaced by [f_inflate_split], the
    function the contracts are about. *)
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

(** It is what the removal of jumps and then the split of copies give
    for the client.  Computed. *)
Example split_prog_is_both : Whole.both = Some split_prog.
Proof. vm_compute. reflexivity. Qed.

(** ** The contract for [main]

    It returns 1, which is [Z_STREAM_END], or -4, which is
    [Z_MEM_ERROR], when no memory could be had.  Nothing is said of
    what is left in memory. *)
Definition main_spec : ident * funspec :=
 DECLARE client_clight._main
  WITH gv : globals
  PRE [] main_pre split_prog tt gv
  POST [ tint ]
    EX r : Z,
    PROP (r = 1 \/ r = -4) RETURN (Vint (Int.repr r)) SEP (TT).

(** ** Every contract of the program

    All other functions of the program are given none, and VST then
    gives each one that can never be used. *)
Definition Ginit (token : val -> Z -> mpred) : funspecs :=
  ltac:(with_library split_prog
          [memcpy_spec; memset_spec; zcalloc_spec token; zcfree_spec token;
           inflateStateCheck_shares_spec; inflateResetKeep_spec;
           inflateReset_spec; inflateReset2_spec; inflateInit2__spec token;
           inflate_raw_stored_spec; inflateEnd_spec token; main_spec]).

Definition Espec (token : val -> Z -> mpred) : OracleKind :=
  add_funspecs NullExtension.Espec (ext_link_prog split_prog) (Ginit token).

(** ** The statement to be proven

    Whatever the token is: if the outside functions meet the contracts
    they were given, the client as clightgen gives it never goes wrong.
    So it is enough that they meet them for one token. *)
Definition client_statement : Prop :=
  forall token : val -> Z -> mpred,
  more_permission_same_call -> inline_calls_deterministic ->
  @outside_functions_meet (Espec token) split_prog ->
  Reach.outside_calls_within_reach ->
  never_goes_wrong client_clight.prog.
