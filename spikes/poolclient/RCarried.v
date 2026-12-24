(** * zlib's reporting client over the pool, carried to executions

    [whole_verified] is VST's statement.  Here it is carried to
    CompCert's executions, with the hypotheses in VST's words: that
    the outside functions meet their contracts.  [RBytes.v] and
    [RDeclared.v] put hypotheses in CompCert's words in their place.

    - [client_never_goes_wrong]: the client as clightgen gives it
      never goes wrong.
    - [client_reports]: what holds at every call of [report], in every
      execution of the program with its jumps removed and its copies
      split: [reported].

    How the second is had.  VST's proof says that the precondition of
    every outside call the program makes holds
    ([ReachSound.reachable_osafe]).  The precondition of [report]
    holds the answer, the bytes and the pool with none out.
    [ArrayLoaded.array_in_memory] carries the bytes to CompCert's
    memory, and [IntLoaded.uint_in_memory] the pool's count. *)
Require Import VST.floyd.proofauto.
Require Import VST.veric.semax_ext VST.veric.juicy_extspec VST.veric.juicy_mem.
Require Import VST.sepcomp.extspec.
Require Import VST.floyd.extcall_lemmas.
Require Import compcert.common.Events.
From compcert Require Import Smallstep Behaviors Globalenvs.
From fvzlib.proofs.lib Require Import Executions Soundness.
From fvzlib.proofs.lib Require Jumps JumpsSound Copies CopiesSound Reach.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import InitContracts ExtSpec.
From fvzlib.proofs.lib Require Import OutsideSound ReachSound.
Require Import AllocAPI.
Require prog_clight PoolSize Base PoolContracts StartAddr.
Require Import ZWhole ZClient ZBoth ZBothKeep RStatement RAssemble ArrayLoaded IntLoaded.

Notation Vz := Base.Vprog (only parsing).

(** ** The memory the program starts in

    The program has variables: the messages of [inflate.c], the table
    of messages of [zutil.c], which holds addresses, and the pool.
    Each is checked to be laid out as CompCert asks. *)
Lemma split_starts : exists m, Genv.init_mem split_prog = Some m.
Proof. apply StartAddr.starts. vm_compute. reflexivity. Qed.

(** With [k] blocks out, the pool's count holds [k]. *)
Lemma mgr_count gv k sh n (bytes : list val) p :
  has_ext tt *
  (data_at sh (tarray tuchar n) bytes p * (PoolContracts.mem_mgr gv k * emp))
  |-- data_at Ews tuint (Vint (Int.repr k)) (gv prog_clight._pool_out) * TT.
Proof. unfold PoolContracts.mem_mgr. Intros i fl j. cancel. Qed.

Lemma bytes_first gv k sh n (bytes : list val) p :
  has_ext tt *
  (data_at sh (tarray tuchar n) bytes p * (PoolContracts.mem_mgr gv k * emp))
  |-- data_at sh (tarray tuchar n) bytes p * TT.
Proof. cancel. Qed.

(** What VST calls the address of a global at an outside call is the
    address of the program's symbol. *)
Lemma gvars_symbol (g : Genv.t (Ctypes.fundef function) type) gv i :
  gvars_denote gv
    (Clight_seplog.mkEnv
       (filter_genv (symb2genv (semax.genv_symb_injective g))) [] []) ->
  gv i = match Genv.find_symbol g i with
         | Some b => Vptr b Ptrofs.zero
         | None => Vundef
         end.
Proof. unfold gvars_denote. intros ->. reflexivity. Qed.

Lemma ubyte_is (bt : byte) z :
  0 <= z < 256 -> Vubyte bt = Vint (Int.repr z) -> bt = Byte.repr z.
Proof.
  intros Hz E. unfold Vubyte in E.
  assert (E' : Int.repr (Byte.unsigned bt) = Int.repr z) by congruence.
  apply repr_inj_unsigned in E'; [ | pose proof (Byte.unsigned_range bt); rep_lia | rep_lia ].
  rewrite <- E'. symmetry. apply Byte.repr_unsigned.
Qed.

Lemma bytes_are (b0 b1 : byte) :
  map Vubyte [b0; b1] = [Vint (Int.repr 72); Vint (Int.repr 105)] ->
  [b0; b1] = [Byte.repr 72; Byte.repr 105].
Proof.
  intros E.
  assert (E0 : nth 0 (map Vubyte [b0; b1]) Vundef
               = nth 0 [Vint (Int.repr 72); Vint (Int.repr 105)] Vundef)
    by (rewrite E; reflexivity).
  assert (E1 : nth 1 (map Vubyte [b0; b1]) Vundef
               = nth 1 [Vint (Int.repr 72); Vint (Int.repr 105)] Vundef)
    by (rewrite E; reflexivity).
  change (Vubyte b0 = Vint (Int.repr 72)) in E0.
  change (Vubyte b1 = Vint (Int.repr 105)) in E1.
  rewrite (ubyte_is b0 72 ltac:(lia) E0), (ubyte_is b1 105 ltac:(lia) E1).
  reflexivity.
Qed.

Lemma Gr_norepeat : funspecs_norepeat Gr.
Proof. apply compute_funspecs_norepeat_e. reflexivity. Qed.

Lemma report_in :
  In (ext_link_prog split_prog "report"%string, snd report_spec) Gr.
Proof. unfold Gr. repeat (first [ left; reflexivity | right ]). Qed.

(** ** What is said of a call of [report], in CompCert's memory

    [reported args m]: the arguments are an answer, a pointer and a
    length, and one of two things is so.

    - **The answer is 1, the length is 2, and memory holds the bytes
      72 and 105 at the pointer.**  Then the pool is not one that may
      refuse zlib's state.
    - **The answer is -4 and the length is 0.**  Then the pool is one
      that may refuse it.

    Either way the pool's own count of blocks out, the variable
    [pool_out] of the program, holds 0 in memory. *)
Definition reported (args : list val) (m : mem) : Prop :=
  exists status n b ofs bo,
    args = [Vint (Int.repr status); Vptr b ofs; Vlong (Int64.repr n)] /\
    ((status = 1 /\ n = 2 /\ ~ may_refuse /\
      Mem.loadbytes m b (Ptrofs.unsigned ofs) 2
      = Some [Byte (Byte.repr 72); Byte (Byte.repr 105)]) \/
     (status = -4 /\ n = 0 /\ may_refuse)) /\
    Genv.find_symbol (Genv.globalenv split_prog) prog_clight._pool_out
    = Some bo /\
    Mem.load Mint32 m bo 0 = Some (Vint Int.zero).

(** A safe state at a call of [report]: what [reported] says. *)
Lemma safe_report_call targs tres cc args k m :
  @osafe RStatement.Espec split_prog
    (Core.Callstate (External report_ef targs tres cc) args k) m ->
  reported args m.
Proof.
  intro Hq.
  destruct (@osafe_cases _ _ _ _ Hq) as [(v & E) | [(q' & m2 & St) | X]].
  - discriminate E.
  - inv St. discriminate.
  - destruct X as (ef & targs' & tres' & cc' & args' & k' & w & z & jm0
                   & E & -> & P).
    inv E.
    destruct (@add_funspecs_ext_spec (ext_link_prog split_prog) unit
                (@OK_spec NullExtension.Espec) Gr "report"%string
                _ _ _ _ _ _ _ Gr_norepeat report_in w)
      as (fr & t & Hpre & _).
    destruct (Hpre _ _ _ _ _ P) as (Hty & phi0 & phi1 & J & HP & _ & _).
    destruct t as (ts & (((((sh & status) & out) & n) & p) & gv)). simpl in HP.
    unfold PROPx, PARAMSx, GLOBALSx, LOCALx, SEPx, argsassert2assert, local, lift1
      in HP.
    simpl in HP. unfold_lift in HP. simpl in HP.
    destruct HP as [(Rsh & Hout & Hn & _) [Eargs [[Hgv _] HS]]].
    assert (Ea : args' = [Vint (Int.repr status); p; Vlong (Int64.repr n)])
      by exact Eargs.
    clear Eargs. subst args'.
    (* with none out, the count holds 0 *)
    pose proof HS as HC.
    destruct (mgr_count gv 0 sh n (map Vint (map Int.repr out)) p) as [MC].
    apply MC in HC.
    destruct HC as (qa & qb & Jq & Hc & _).
    destruct (sepalg.join_assoc Jq J) as (qc & _ & Jc).
    destruct (uint_in_memory jm0 qa qc Ews (Int.repr 0)
                (gv prog_clight._pool_out) Jc
                (writable_readable writable_Ews) Hc)
      as (bo & ofo & Ep & Ld).
    pose proof (gvars_symbol _ gv prog_clight._pool_out Hgv) as Eg.
    rewrite Eg in Ep.
    destruct (Genv.find_symbol (Genv.globalenv split_prog) prog_clight._pool_out)
      as [b0 |] eqn:Fs; [| discriminate Ep].
    assert (b0 = bo /\ Ptrofs.zero = ofo) as [-> <-] by (inversion Ep; auto).
    clear Ep. rewrite Ptrofs.unsigned_zero in Ld.
    (* the bytes *)
    destruct (bytes_first gv 0 sh n (map Vint (map Int.repr out)) p) as [BF].
    apply BF in HS.
    destruct HS as (pa & pb & Jab & Hd & _).
    destruct Hout as [(-> & -> & Fit) | (-> & -> & May)].
    + (* 1 and the two bytes *)
      change (Zlength [72; 105]) with 2 in Hn. subst n.
      destruct (sepalg.join_assoc Jab J) as (pc & _ & Jd).
      destruct (array_in_memory jm0 pa pc sh [Int.repr 72; Int.repr 105] p Jd
                  Rsh Hd) as (b & ofs & bts & -> & Lb & Mb & LB).
      change (Zlength [Int.repr 72; Int.repr 105]) with 2 in LB, Lb.
      assert (Eb : bts = [Byte.repr 72; Byte.repr 105]).
      { destruct bts as [| b0 [| b1 [| b2 r]]].
        - exfalso. revert Lb. rewrite Zlength_nil. lia.
        - exfalso. revert Lb. rewrite Zlength_cons, Zlength_nil. lia.
        - apply bytes_are. exact Mb.
        - exfalso. revert Lb. rewrite !Zlength_cons.
          pose proof (Zlength_nonneg r). lia. }
      subst bts.
      exists 1, 2, b, ofs, bo. split; [reflexivity |].
      split; [left; auto |]. split; [exact Fs | exact Ld].
    + (* -4 and no bytes: the pointer is still a pointer *)
      change (Zlength (@nil Z)) with 0 in Hn. subst n.
      assert (Pp : isptr p).
      { destruct (data_at_local_facts sh (tarray tuchar 0)
                    (map Vint (map Int.repr (@nil Z))) p) as [LF].
        apply LF in Hd. destruct Hd as [(Hp & _) _]. exact Hp. }
      destruct p; try contradiction.
      exists (-4), 0, b, i, bo. split; [reflexivity |].
      split; [right; auto |]. split; [exact Fs | exact Ld].
Qed.

(** ** The two statements, with the hypotheses in VST's words *)
Definition client_statement : Prop :=
  more_permission_same_call -> inline_calls_deterministic ->
  @outside_functions_meet RStatement.Espec split_prog ->
  Reach.outside_calls_within_reach ->
  never_goes_wrong prog_clight.prog.

Definition client_reports_statement : Prop :=
  more_permission_same_call -> inline_calls_deterministic ->
  @outside_functions_meet RStatement.Espec split_prog ->
  forall s, reachable split_prog s ->
  forall targs tres cc args k m,
    s = Callstate (External report_ef targs tres cc) args k m ->
    reported args m.

(** ** The program with its jumps removed and its copies split *)
Theorem split_never_goes_wrong :
  more_permission_same_call -> inline_calls_deterministic ->
  @outside_functions_meet RStatement.Espec split_prog ->
  never_goes_wrong split_prog.
Proof.
  intros Jsub det Meet. destruct split_starts as (m0 & Hm).
  pose proof whole_verified as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (verified_program_with_outside_calls_never_goes_wrong
            (Espec := RStatement.Espec) Jsub det
            split_prog _ _ m0 prog_clight.f_main _ V Hm).
  - intros v ora jm _ _. exact I.
  - intros v z jm. exact I.
  - apply VST.veric.SequentialClight.add_funspecs_frame'.
    repeat intro. contradiction.
  - intros ef w tys args z jm P.
    eapply (add_funspecs_pre_typed (@OK_spec NullExtension.Espec)
              (ext_link_prog split_prog) Gr); [| exact P].
    intros. contradiction.
  - exact Meet.
  - vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** ** The program as clightgen gives it *)
Theorem client_never_goes_wrong : client_statement.
Proof.
  intros Jsub det Meet Out.
  pose proof split_prog_is_both as B. unfold ZWhole.both in B.
  destruct (Jumps.remove_jumps_program
              [(inflate_clight._inflate, inflate_clight._inf_leave)]
              prog_clight.prog) as [tp1 |] eqn:J; [| discriminate].
  eapply JumpsSound.jumps_removed; [exact J |].
  refine (proj1 (CopiesSound.copies_split_checked ZWhole.code_shape
                   [inflate_clight._inflate] tp1 split_prog B
                   (split_never_goes_wrong Jsub det Meet) _ Out)).
  vm_compute. reflexivity.
Qed.

(** Every state the program reaches is safe. *)
Lemma report_reachable_osafe :
  more_permission_same_call -> inline_calls_deterministic ->
  @outside_functions_meet RStatement.Espec split_prog ->
  forall s, reachable split_prog s ->
  exists q m,
    s = Core.CC_core_to_CC_state q m /\ @osafe RStatement.Espec split_prog q m.
Proof.
  intros Jsub det Meet s R.
  destruct split_starts as (m0 & Hm).
  pose proof whole_verified as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (reachable_osafe
            (Espec := RStatement.Espec) Jsub det split_prog _ _ m0
            prog_clight.f_main _ V Hm);
    [ intros v ora jm _ _; exact I
    | intros v z jm; exact I
    | apply VST.veric.SequentialClight.add_funspecs_frame';
      repeat intro; contradiction
    | intros ef w tys args0 z jm P;
      eapply (add_funspecs_pre_typed (@OK_spec NullExtension.Espec)
                (ext_link_prog split_prog) Gr); [| exact P];
      intros; contradiction
    | exact Meet
    | vm_compute; reflexivity
    | exact R ].
Qed.

(** ** What holds at every call of [report] *)
Theorem client_reports : client_reports_statement.
Proof.
  intros Jsub det Meet s R targs tres cc args k m ->.
  destruct (report_reachable_osafe Jsub det Meet _ R) as (q & m1 & E & Hq).
  destruct q; simpl in E; try discriminate E. inv E.
  eapply safe_report_call; eauto.
Qed.
