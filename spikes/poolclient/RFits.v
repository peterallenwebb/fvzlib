(** * The client over a pool that can hold zlib's state: what is
      reported

    For a pool with at least one cell, of at least the size of zlib's
    state.  The pool is then not one that may refuse the state when no
    block is out, so of the two things [RCarried.reported] allows only
    the first is left.

    [client_reports_the_output]: in every execution of the program
    with its jumps removed and its copies split, at every call of
    [report], the answer is 1, which is [Z_STREAM_END]; the length is
    2; memory holds the bytes 72 and 105 at the pointer; and the pool's
    own count of blocks out holds 0. *)
Require Import VST.floyd.proofauto.
Require Import compcert.common.Events.
From compcert Require Import Smallstep Behaviors Globalenvs.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import InitContracts.
From fvzlib.proofs.lib Require Import OutsideSound.
Require Import SizedModel MemsetModel MemcpyModel.
Require Import fvzlib.proofs.lib.Executions fvzlib.proofs.lib.Soundness.
Require ClientBytes.
From fvzlib.proofs.lib Require Import Declared DeclaredSound ReachSound.
Require Import AllocAPI.
Require prog_clight PoolSize Base PoolContracts.
Require Import ZClient RStatement RCarried RCanHold RBytes RDeclared.

(** The pool has a cell, and a cell holds the state. *)
Lemma state_fits : ~ may_refuse.
Proof.
  unfold may_refuse. cbn [refuses PoolContracts.pool_allocator].
  change (sizeof tstate) with 7176.
  unfold PoolContracts.cell_size, PoolSize.cellw, PoolSize.ncells. lia.
Qed.

Definition reported_the_output (args : list val) (m : mem) : Prop :=
  exists b ofs bo,
    args = [Vint (Int.repr 1); Vptr b ofs; Vlong (Int64.repr 2)] /\
    Mem.loadbytes m b (Ptrofs.unsigned ofs) 2
    = Some [Byte (Byte.repr 72); Byte (Byte.repr 105)] /\
    Genv.find_symbol (Genv.globalenv split_prog) prog_clight._pool_out
    = Some bo /\
    Mem.load Mint32 m bo 0 = Some (Vint Int.zero).

Lemma reported_fits args m : reported args m -> reported_the_output args m.
Proof.
  intros (status & n & b & ofs & bo & Ea & [(-> & -> & _ & L) | (_ & _ & May)]
          & Fs & Ld).
  - exists b, ofs, bo. auto.
  - exfalso. exact (state_fits May).
Qed.

Definition client_reports_the_output_statement : Prop :=
  more_permission_same_call ->
  builtins_one_result client_builtins ->
  ClientBytes.behaves_as memcpy_ef model_memcpy ->
  ClientBytes.behaves_as memset_ef model_memset ->
  ClientBytes.behaves_as report_ef model_report ->
  forall s, reachable split_prog s ->
  forall targs tres cc args k m,
    s = Callstate (External report_ef targs tres cc) args k m ->
    reported_the_output args m.

Theorem client_reports_the_output : client_reports_the_output_statement.
Proof.
  intros Jsub B1 Hcpy Hset Hrep s R targs tres cc args k m E.
  apply reported_fits.
  exact (client_reports_declared Jsub B1 Hcpy Hset Hrep s R targs tres cc args k m E).
Qed.
