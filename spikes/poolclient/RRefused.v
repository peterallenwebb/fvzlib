(** * The client over a pool that cannot hold zlib's state: what is
      reported

    For a pool whose cell is smaller than zlib's state.  Such a pool
    may refuse the state, so [inflateInit2_] answers -4 and of the two
    things [RCarried.reported] allows only the second is left.

    [client_reports_no_memory]: in every execution of the program with
    its jumps removed and its copies split, at every call of [report],
    the answer is -4, which is [Z_MEM_ERROR]; the length is 0; and the
    pool's own count of blocks out holds 0.

    This is the path of [inflateInit2_] that the pool as sized for the
    client never takes. *)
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

(** A cell does not hold the state. *)
Lemma state_refused : may_refuse.
Proof.
  unfold may_refuse. cbn [refuses PoolContracts.pool_allocator].
  change (sizeof tstate) with 7176.
  unfold PoolContracts.cell_size, PoolSize.cellw, PoolSize.ncells. lia.
Qed.

Definition reported_no_memory (args : list val) (m : mem) : Prop :=
  exists b ofs bo,
    args = [Vint (Int.repr (-4)); Vptr b ofs; Vlong (Int64.repr 0)] /\
    Genv.find_symbol (Genv.globalenv split_prog) prog_clight._pool_out
    = Some bo /\
    Mem.load Mint32 m bo 0 = Some (Vint Int.zero).

Lemma reported_refused args m : reported args m -> reported_no_memory args m.
Proof.
  intros (status & n & b & ofs & bo & Ea & [(_ & _ & Fit & _) | (-> & -> & _)]
          & Fs & Ld).
  - exfalso. exact (Fit state_refused).
  - exists b, ofs, bo. auto.
Qed.

Definition client_reports_no_memory_statement : Prop :=
  more_permission_same_call ->
  builtins_one_result client_builtins ->
  ClientBytes.behaves_as memcpy_ef model_memcpy ->
  ClientBytes.behaves_as memset_ef model_memset ->
  ClientBytes.behaves_as report_ef model_report ->
  forall s, reachable split_prog s ->
  forall targs tres cc args k m,
    s = Callstate (External report_ef targs tres cc) args k m ->
    reported_no_memory args m.

Theorem client_reports_no_memory : client_reports_no_memory_statement.
Proof.
  intros Jsub B1 Hcpy Hset Hrep s R targs tres cc args k m E.
  apply reported_refused.
  exact (client_reports_declared Jsub B1 Hcpy Hset Hrep s R targs tres cc args k m E).
Qed.
