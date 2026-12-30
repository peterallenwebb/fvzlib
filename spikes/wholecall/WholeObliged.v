(** * The function meets every obligation, and zlib's kept runs are its runs

    **Every run of [whole_call] from the start, on a zlib stream or on
    a raw one, meets the obligations whole:** [run_obliged].  That is
    [obliged] of [InflateStream.v]: obligations 0 to 10, 13 and 15 to
    24 ([run_meets] and
    [raw_run_meets]), 25 and 26 ([run_delivers]) and 27
    ([run_refuses_reserved]).

    **The runs of pristine zlib that the text is checked with are runs
    of the function, call for call, and so meet the obligations whole.**
    The 30 runs of [CaseRuns.v], of [spikes/streamobligations], which
    [cases.c] wrote from zlib 1.4: for each, the function given the
    same calls gives the same answers, by computation; and so the run
    is [obliged].  Before 2026-12-29 each was proven to meet [meets]
    only, by hand, in [Cases.v].

    The second part is written by [obliged.py] from [CaseRuns.v]. *)
From Stdlib Require Import List ZArith.
Require Import Whole WholeMeets WholeRaw WholeDelivers Reserved.
Require InflateStream CaseRuns.
Import ListNotations.

Module S := InflateStream.

Theorem run_obliged k cs es :
  run (start k) cs = Some es -> S.obliged k es.
Proof.
  intro R. split; [|split].
  - destruct k; [exact (run_meets _ _ R) | exact (raw_run_meets _ _ R)].
  - exact (run_delivers _ _ _ R).
  - exact (run_refuses_reserved _ _ _ R).
Qed.

(** ** zlib's kept runs *)

Lemma pending_copy_is_a_run :
  run (start S.Raw) (map fst CaseRuns.pending_copy) = Some CaseRuns.pending_copy.
Proof. vm_compute. reflexivity. Qed.
Theorem pending_copy_obliged : S.obliged S.Raw CaseRuns.pending_copy.
Proof. exact (run_obliged _ _ _ pending_copy_is_a_run). Qed.

Lemma finish_no_room_is_a_run :
  run (start S.Raw) (map fst CaseRuns.finish_no_room) = Some CaseRuns.finish_no_room.
Proof. vm_compute. reflexivity. Qed.
Theorem finish_no_room_obliged : S.obliged S.Raw CaseRuns.finish_no_room.
Proof. exact (run_obliged _ _ _ finish_no_room_is_a_run). Qed.

Lemma raw_all_room_is_a_run :
  run (start S.Raw) (map fst CaseRuns.raw_all_room) = Some CaseRuns.raw_all_room.
Proof. vm_compute. reflexivity. Qed.
Theorem raw_all_room_obliged : S.obliged S.Raw CaseRuns.raw_all_room.
Proof. exact (run_obliged _ _ _ raw_all_room_is_a_run). Qed.

Lemma raw_all_room_finish_is_a_run :
  run (start S.Raw) (map fst CaseRuns.raw_all_room_finish) = Some CaseRuns.raw_all_room_finish.
Proof. vm_compute. reflexivity. Qed.
Theorem raw_all_room_finish_obliged : S.obliged S.Raw CaseRuns.raw_all_room_finish.
Proof. exact (run_obliged _ _ _ raw_all_room_finish_is_a_run). Qed.

Lemma aa_whole_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.aa_whole) = Some CaseRuns.aa_whole.
Proof. vm_compute. reflexivity. Qed.
Theorem aa_whole_obliged : S.obliged S.Zlib_wrapped CaseRuns.aa_whole.
Proof. exact (run_obliged _ _ _ aa_whole_is_a_run). Qed.

Lemma aa_no_memory_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.aa_no_memory) = Some CaseRuns.aa_no_memory.
Proof. vm_compute. reflexivity. Qed.
Theorem aa_no_memory_obliged : S.obliged S.Zlib_wrapped CaseRuns.aa_no_memory.
Proof. exact (run_obliged _ _ _ aa_no_memory_is_a_run). Qed.

Lemma aa_finish_nine_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.aa_finish_nine) = Some CaseRuns.aa_finish_nine.
Proof. vm_compute. reflexivity. Qed.
Theorem aa_finish_nine_obliged : S.obliged S.Zlib_wrapped CaseRuns.aa_finish_nine.
Proof. exact (run_obliged _ _ _ aa_finish_nine_is_a_run). Qed.

Lemma dictionary_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.dictionary) = Some CaseRuns.dictionary.
Proof. vm_compute. reflexivity. Qed.
Theorem dictionary_obliged : S.obliged S.Zlib_wrapped CaseRuns.dictionary.
Proof. exact (run_obliged _ _ _ dictionary_is_a_run). Qed.

Lemma bad_check_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.bad_check) = Some CaseRuns.bad_check.
Proof. vm_compute. reflexivity. Qed.
Theorem bad_check_obliged : S.obliged S.Zlib_wrapped CaseRuns.bad_check.
Proof. exact (run_obliged _ _ _ bad_check_is_a_run). Qed.

Lemma bad_check_exact_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.bad_check_exact) = Some CaseRuns.bad_check_exact.
Proof. vm_compute. reflexivity. Qed.
Theorem bad_check_exact_obliged : S.obliged S.Zlib_wrapped CaseRuns.bad_check_exact.
Proof. exact (run_obliged _ _ _ bad_check_exact_is_a_run). Qed.

Lemma bad_check_exact_finish_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.bad_check_exact_finish) = Some CaseRuns.bad_check_exact_finish.
Proof. vm_compute. reflexivity. Qed.
Theorem bad_check_exact_finish_obliged : S.obliged S.Zlib_wrapped CaseRuns.bad_check_exact_finish.
Proof. exact (run_obliged _ _ _ bad_check_exact_finish_is_a_run). Qed.

Lemma bad_check_split_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.bad_check_split) = Some CaseRuns.bad_check_split.
Proof. vm_compute. reflexivity. Qed.
Theorem bad_check_split_obliged : S.obliged S.Zlib_wrapped CaseRuns.bad_check_split.
Proof. exact (run_obliged _ _ _ bad_check_split_is_a_run). Qed.

Lemma raw_sync_is_a_run :
  run (start S.Raw) (map fst CaseRuns.raw_sync) = Some CaseRuns.raw_sync.
Proof. vm_compute. reflexivity. Qed.
Theorem raw_sync_obliged : S.obliged S.Raw CaseRuns.raw_sync.
Proof. exact (run_obliged _ _ _ raw_sync_is_a_run). Qed.

Lemma no_header_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.no_header) = Some CaseRuns.no_header.
Proof. vm_compute. reflexivity. Qed.
Theorem no_header_obliged : S.obliged S.Zlib_wrapped CaseRuns.no_header.
Proof. exact (run_obliged _ _ _ no_header_is_a_run). Qed.

Lemma dictionary_split_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.dictionary_split) = Some CaseRuns.dictionary_split.
Proof. vm_compute. reflexivity. Qed.
Theorem dictionary_split_obliged : S.obliged S.Zlib_wrapped CaseRuns.dictionary_split.
Proof. exact (run_obliged _ _ _ dictionary_split_is_a_run). Qed.

Lemma dictionary_split_finish_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.dictionary_split_finish) = Some CaseRuns.dictionary_split_finish.
Proof. vm_compute. reflexivity. Qed.
Theorem dictionary_split_finish_obliged : S.obliged S.Zlib_wrapped CaseRuns.dictionary_split_finish.
Proof. exact (run_obliged _ _ _ dictionary_split_finish_is_a_run). Qed.

Lemma aa_header_split_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.aa_header_split) = Some CaseRuns.aa_header_split.
Proof. vm_compute. reflexivity. Qed.
Theorem aa_header_split_obliged : S.obliged S.Zlib_wrapped CaseRuns.aa_header_split.
Proof. exact (run_obliged _ _ _ aa_header_split_is_a_run). Qed.

Lemma header_no_room_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.header_no_room) = Some CaseRuns.header_no_room.
Proof. vm_compute. reflexivity. Qed.
Theorem header_no_room_obliged : S.obliged S.Zlib_wrapped CaseRuns.header_no_room.
Proof. exact (run_obliged _ _ _ header_no_room_is_a_run). Qed.

Lemma block_byte_no_room_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.block_byte_no_room) = Some CaseRuns.block_byte_no_room.
Proof. vm_compute. reflexivity. Qed.
Theorem block_byte_no_room_obliged : S.obliged S.Zlib_wrapped CaseRuns.block_byte_no_room.
Proof. exact (run_obliged _ _ _ block_byte_no_room_is_a_run). Qed.

Lemma aa_cut_check_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.aa_cut_check) = Some CaseRuns.aa_cut_check.
Proof. vm_compute. reflexivity. Qed.
Theorem aa_cut_check_obliged : S.obliged S.Zlib_wrapped CaseRuns.aa_cut_check.
Proof. exact (run_obliged _ _ _ aa_cut_check_is_a_run). Qed.

Lemma aa_nine_window_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.aa_nine_window) = Some CaseRuns.aa_nine_window.
Proof. vm_compute. reflexivity. Qed.
Theorem aa_nine_window_obliged : S.obliged S.Zlib_wrapped CaseRuns.aa_nine_window.
Proof. exact (run_obliged _ _ _ aa_nine_window_is_a_run). Qed.

Lemma aa_nine_no_window_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.aa_nine_no_window) = Some CaseRuns.aa_nine_no_window.
Proof. vm_compute. reflexivity. Qed.
Theorem aa_nine_no_window_obliged : S.obliged S.Zlib_wrapped CaseRuns.aa_nine_no_window.
Proof. exact (run_obliged _ _ _ aa_nine_no_window_is_a_run). Qed.

Lemma aa_no_room_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.aa_no_room) = Some CaseRuns.aa_no_room.
Proof. vm_compute. reflexivity. Qed.
Theorem aa_no_room_obliged : S.obliged S.Zlib_wrapped CaseRuns.aa_no_room.
Proof. exact (run_obliged _ _ _ aa_no_room_is_a_run). Qed.

Lemma stored_length_no_room_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.stored_length_no_room) = Some CaseRuns.stored_length_no_room.
Proof. vm_compute. reflexivity. Qed.
Theorem stored_length_no_room_obliged : S.obliged S.Zlib_wrapped CaseRuns.stored_length_no_room.
Proof. exact (run_obliged _ _ _ stored_length_no_room_is_a_run). Qed.

Lemma stored_no_room_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.stored_no_room) = Some CaseRuns.stored_no_room.
Proof. vm_compute. reflexivity. Qed.
Theorem stored_no_room_obliged : S.obliged S.Zlib_wrapped CaseRuns.stored_no_room.
Proof. exact (run_obliged _ _ _ stored_no_room_is_a_run). Qed.

Lemma pending_copy_and_more_is_a_run :
  run (start S.Raw) (map fst CaseRuns.pending_copy_and_more) = Some CaseRuns.pending_copy_and_more.
Proof. vm_compute. reflexivity. Qed.
Theorem pending_copy_and_more_obliged : S.obliged S.Raw CaseRuns.pending_copy_and_more.
Proof. exact (run_obliged _ _ _ pending_copy_and_more_is_a_run). Qed.

Lemma identifier_block_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.identifier_block) = Some CaseRuns.identifier_block.
Proof. vm_compute. reflexivity. Qed.
Theorem identifier_block_obliged : S.obliged S.Zlib_wrapped CaseRuns.identifier_block.
Proof. exact (run_obliged _ _ _ identifier_block_is_a_run). Qed.

Lemma bad_block_type_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.bad_block_type) = Some CaseRuns.bad_block_type.
Proof. vm_compute. reflexivity. Qed.
Theorem bad_block_type_obliged : S.obliged S.Zlib_wrapped CaseRuns.bad_block_type.
Proof. exact (run_obliged _ _ _ bad_block_type_is_a_run). Qed.

Lemma codes_refused_late_is_a_run :
  run (start S.Raw) (map fst CaseRuns.codes_refused_late) = Some CaseRuns.codes_refused_late.
Proof. vm_compute. reflexivity. Qed.
Theorem codes_refused_late_obliged : S.obliged S.Raw CaseRuns.codes_refused_late.
Proof. exact (run_obliged _ _ _ codes_refused_late_is_a_run). Qed.

Lemma aa_bytewise_is_a_run :
  run (start S.Zlib_wrapped) (map fst CaseRuns.aa_bytewise) = Some CaseRuns.aa_bytewise.
Proof. vm_compute. reflexivity. Qed.
Theorem aa_bytewise_obliged : S.obliged S.Zlib_wrapped CaseRuns.aa_bytewise.
Proof. exact (run_obliged _ _ _ aa_bytewise_is_a_run). Qed.
