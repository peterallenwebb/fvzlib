(** * Runs that the draft obligations for a dictionary refuse, of a raw stream

    A DRAFT.  Each is a way a decoder could break one of the rules of
    [DRawObligations.v], as a run of things done to a raw stream, and a
    proof that [rmeets] does not hold of it.  They show that the text
    says something; they do not show that it says enough.

    The stream is the one [DAnswers.v] computes: after the dictionary
    [XYZ], a stored block of [abc] and then a copy of three bytes from
    six back, which stand for [abcXYZ]. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Adler32.
Require InflateStream.
Require DWhole.
Require Import DAnswers DStream DObligations DRawObligations.
Import ListNotations.
Import InflateStream.

Definition the_data : list Z := [97; 98; 99; 88; 89; 90]%Z.

Lemma the_stream : raw_after_dict xyz abc_then_six_back the_data.
Proof. exact a_raw_stream_after_xyz. Qed.

Definition rtakes (given : list Z) (rm : nat) (f : flush) (r : Z) (n : nat)
    (w : list Z) : did :=
  Inflated {| given := given; room := rm; how := f; granted := true |}
    {| ret := r; used := n; written := w; asked := false;
       total_in := 0; total_out := 0; adler := 0 |}.

(** The dictionary, given at the start and taken. *)
Definition gives : did := Gave xyz true Z_OK true.

Ltac rbytes_given :=
  let d := fresh "d" in let H := fresh "H" in
  intros d H; cbn in H;
  repeat (destruct H as [<-|H]; [cbn; repeat constructor; lia|]);
  contradiction.

Lemma r_at_the_last t d :
  rmeets (t ++ [d]) -> (forall d', In d' (t ++ [d]) -> given_bytes d') ->
  rrule (rstands t) d.
Proof. intros [H _] B. exact (H t d [] eq_refl B). Qed.

(** ** The dictionary at the start *)

(** It is taken, and no memory is asked for. *)
Example taken_with_no_window :
  ~ rmeets [Gave xyz true Z_OK false].
Proof.
  intro M. apply (r_at_the_last []) in M; [|rbytes_given].
  cbn in M. destruct M as [M _]. discriminate M.
Qed.

(** It is refused though memory was granted. *)
Example refused_with_its_memory :
  ~ rmeets [Gave xyz true Z_STREAM_ERROR true].
Proof.
  intro M. apply (r_at_the_last []) in M; [|rbytes_given].
  cbn in M. destruct M as [_ M]. discriminate M.
Qed.

(** Memory is refused, and it is taken. *)
Example taken_without_its_memory :
  ~ rmeets [Gave xyz false Z_OK true].
Proof.
  intro M. apply (r_at_the_last []) in M; [|rbytes_given].
  cbn in M. destruct M as [_ M]. discriminate M.
Qed.

(** Memory was refused, and a call of [inflate] goes on. *)
Example goes_on_when_dead :
  ~ rmeets [Gave xyz false Z_MEM_ERROR true;
            rtakes abc_then_six_back 64 No_flush Z_STREAM_END 11 the_data].
Proof.
  intro M. apply (r_at_the_last [Gave xyz false Z_MEM_ERROR true]) in M;
    [|rbytes_given].
  cbn in M. destruct M as [M _]. discriminate M.
Qed.

(** ** After the dictionary *)

(** The rule for one call after the dictionary is taken. *)
Lemma the_raw_rule d :
  rmeets ([gives] ++ [d]) ->
  (forall d', In d' ([gives] ++ [d]) -> given_bytes d') ->
  match d with
  | Inflated c a => in_raw_data xyz [] [] c a
  | Gave _ _ _ _ => True
  end.
Proof.
  intros M B. apply (r_at_the_last [gives]) in M; [|exact B].
  destruct d; [exact (proj1 M) | exact I].
Qed.

(** The dictionary is not used: the stream is decoded as if none had
    been given, and so the copy is refused. *)
Example the_dictionary_not_used :
  ~ rmeets [gives; rtakes abc_then_six_back 64 No_flush Z_DATA_ERROR 11
                     [97; 98; 99]%Z].
Proof.
  intro M. apply (the_raw_rule (rtakes _ _ _ _ _ _)) in M; [|rbytes_given].
  destruct M as [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]].
  apply (M eq_refl [] the_data). cbn. exact the_stream.
Qed.

(** Other data is written than the stream stands for with the
    dictionary: the copy takes [abc] again. *)
Example other_data_written :
  ~ rmeets [gives; rtakes abc_then_six_back 64 No_flush Z_STREAM_END 11
                     [97; 98; 99; 97; 98; 99]%Z].
Proof.
  intro M. apply (the_raw_rule (rtakes _ _ _ _ _ _)) in M; [|rbytes_given].
  destruct M as [_ [_ [_ [_ [_ [M _]]]]]].
  destruct (M [] the_data) as [rest X]; [cbn; exact the_stream|].
  discriminate X.
Qed.

(** The whole stream is given with a byte after it, and the byte is
    used too. *)
Example a_byte_past_the_end :
  ~ rmeets [gives; rtakes (abc_then_six_back ++ [0%Z]) 64 No_flush
                     Z_STREAM_END 12 the_data].
Proof.
  intro M. apply (the_raw_rule (rtakes _ _ _ _ _ _)) in M; [|rbytes_given].
  destruct M as [_ [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]]].
  pose proof (M 11 the_data ltac:(cbn; lia) the_stream) as X.
  discriminate X.
Qed.

(** The whole stream is given with a byte after it and room, and the
    call does not end the stream. *)
Example does_not_end :
  ~ rmeets [gives; rtakes (abc_then_six_back ++ [0%Z]) 64 No_flush
                     Z_OK 11 the_data].
Proof.
  intro M. apply (the_raw_rule (rtakes _ _ _ _ _ _)) in M; [|rbytes_given].
  destruct M as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]]]]]].
  destruct (M abc_then_six_back [0%Z] the_data eq_refl the_stream
              ltac:(cbn; lia)) as [X _].
  discriminate X.
Qed.

(** [Z_OK] with [Z_FINISH]. *)
Example ok_with_finish :
  ~ rmeets [gives; rtakes [] 64 Finish Z_OK 0 []].
Proof.
  intro M. apply (the_raw_rule (rtakes _ _ _ _ _ _)) in M; [|rbytes_given].
  destruct M as [_ [_ [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]]]].
  cbn in M. exact (M eq_refl).
Qed.

(** A call stops with input left and room left. *)
Example stops_with_input_and_room :
  ~ rmeets [gives; rtakes [1%Z; 3%Z] 64 No_flush Z_OK 1 []].
Proof.
  intro M. apply (the_raw_rule (rtakes _ _ _ _ _ _)) in M; [|rbytes_given].
  destruct M as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]]]]].
  cbn in M. destruct (M (or_introl eq_refl)) as [X|X]; discriminate X.
Qed.

(** Memory is asked for after the dictionary. *)
Example asks_for_memory_again :
  ~ rmeets [gives;
            Inflated {| given := []; room := 64; how := No_flush;
                        granted := true |}
              {| ret := Z_BUF_ERROR; used := 0; written := []; asked := true;
                 total_in := 0; total_out := 0; adler := 0 |}].
Proof.
  intro M. apply (the_raw_rule (Inflated _ _)) in M; [|rbytes_given].
  destruct M as [M _]. discriminate M.
Qed.

(** ** Over *)
Definition rends : did :=
  rtakes abc_then_six_back 64 No_flush Z_STREAM_END 11 the_data.

Example rended : rstands [gives; rends] = ROver Z_STREAM_END 0 0.
Proof. vm_compute. reflexivity. Qed.

(** After the end, a call that uses a byte and writes one. *)
Example goes_on_after_the_end :
  ~ rmeets [gives; rends; rtakes [0%Z] 64 No_flush Z_OK 1 [65%Z]].
Proof.
  intro M. apply (r_at_the_last [gives; rends]) in M; [|rbytes_given].
  rewrite rended in M. cbn in M. destruct M as [M _]. discriminate M.
Qed.

(** After a refusal, a call that goes on. *)
Example goes_on_after_a_refusal :
  ~ rmeets [gives; rtakes [7%Z] 64 No_flush Z_DATA_ERROR 1 [];
            rtakes [0%Z] 64 No_flush Z_OK 1 [65%Z]].
Proof.
  intro M.
  apply (r_at_the_last [gives; rtakes [7%Z] 64 No_flush Z_DATA_ERROR 1 []])
    in M; [|rbytes_given].
  cbn in M. destruct M as [M _]. discriminate M.
Qed.

(** ** What the text lets by, on purpose

    By the owner's decision of 2026-12-27 a dictionary given in the
    middle is put off.  So after one the text promises nothing of the
    data: the stream is free, with its counters as they stood, and a
    call after it may write any bytes at all within its room. *)
Example nothing_after_a_dictionary_in_the_middle :
  rstands [gives; rtakes [1%Z] 64 No_flush Z_OK 1 []; gives] = RFree 1 0 false.
Proof. vm_compute. reflexivity. Qed.

(** ** After a dictionary given at another time than the start

    Until 2026-12-28 the text let each of these by: it promised
    nothing at all of a stream given a dictionary at another time.
    The collaborator's review of that day asked for the rules that
    refuse them, and the owner decided so. *)
Definition refused_at_the_start : did := Gave xyz false Z_MEM_ERROR true.
Definition again : did := Gave xyz true Z_OK false.

Definition rfree (given : list Z) (rm : nat) (r : Z) (n : nat) (w : list Z)
    (ask : bool) (tin tout : nat) : did :=
  Inflated {| given := given; room := rm; how := No_flush; granted := true |}
    {| ret := r; used := n; written := w; asked := ask;
       total_in := tin; total_out := tout; adler := 0 |}.

(** Memory was refused at the start.  A second dictionary is taken,
    with its memory, and the stream comes back. *)
Example a_dictionary_brings_it_back :
  ~ rmeets [refused_at_the_start; Gave xyz true Z_OK true;
            rtakes abc_then_six_back 64 No_flush Z_STREAM_END 11 the_data].
Proof.
  intro M.
  apply (r_at_the_last [refused_at_the_start; Gave xyz true Z_OK true]) in M;
    [|rbytes_given].
  vm_compute in M. destruct M as [M _]. discriminate M.
Qed.

(** Memory was refused at the start, and a second dictionary does not
    ask for it. *)
Example dead_and_no_window_asked :
  ~ rmeets [refused_at_the_start; Gave xyz true Z_OK false].
Proof.
  intro M. apply (r_at_the_last [refused_at_the_start]) in M; [|rbytes_given].
  vm_compute in M. destruct M as [M _]. discriminate M.
Qed.

(** Memory is refused to that second dictionary too, and it is taken. *)
Example dead_and_taken_without_memory :
  ~ rmeets [refused_at_the_start; Gave xyz false Z_OK true].
Proof.
  intro M. apply (r_at_the_last [refused_at_the_start]) in M; [|rbytes_given].
  vm_compute in M. destruct M as [_ M]. discriminate M.
Qed.

(** A second dictionary asks for a second window. *)
Example a_second_window_asked :
  ~ rmeets [gives; Gave xyz true Z_OK true].
Proof.
  intro M. apply (r_at_the_last [gives]) in M; [|rbytes_given].
  vm_compute in M. destruct M as [M _]. discriminate M.
Qed.

(** And a third does. *)
Example a_window_asked_when_free :
  ~ rmeets [gives; again; Gave xyz true Z_OK true].
Proof.
  intro M. apply (r_at_the_last [gives; again]) in M; [|rbytes_given].
  vm_compute in M. destruct M as [M _]. discriminate M.
Qed.

(** Free, and a call of [inflate] asks for memory. *)
Example free_and_asks_for_memory :
  ~ rmeets [gives; again; rfree [1%Z] 64 Z_OK 1 [] true 1 0].
Proof.
  intro M. apply (r_at_the_last [gives; again]) in M; [|rbytes_given].
  vm_compute in M. destruct M as [M _]. discriminate M.
Qed.

(** Free, and a call writes more than its room. *)
Example free_and_past_the_room :
  ~ rmeets [gives; again; rfree [1%Z] 1 Z_OK 1 [7; 7]%Z false 1 2].
Proof.
  intro M. apply (r_at_the_last [gives; again]) in M; [|rbytes_given].
  cbn in M. destruct M as [_ [_ [_ [M _]]]]. lia.
Qed.

(** Free, and a call uses more than it was given. *)
Example free_and_past_the_given :
  ~ rmeets [gives; again; rfree [1%Z] 64 Z_OK 2 [] false 2 0].
Proof.
  intro M. apply (r_at_the_last [gives; again]) in M; [|rbytes_given].
  cbn in M. destruct M as [_ [_ [M _]]]. lia.
Qed.

(** Free, and the dictionary's three bytes are counted as written. *)
Example free_and_the_dictionary_counted :
  ~ rmeets [gives; again; rfree [1%Z] 64 Z_OK 1 [7%Z] false 1 4].
Proof.
  intro M. apply (r_at_the_last [gives; again]) in M; [|rbytes_given].
  cbn in M. destruct M as [_ [_ [_ [_ [_ M]]]]]. discriminate M.
Qed.

(** Free, and a call returns [Z_NEED_DICT]. *)
Example free_and_asks_for_a_dictionary :
  ~ rmeets [gives; again; rfree [1%Z] 64 Z_NEED_DICT 1 [] false 1 0].
Proof.
  intro M. apply (r_at_the_last [gives; again]) in M; [|rbytes_given].
  cbn in M. destruct M as [_ [[M|[M|[M|M]]] _]]; discriminate M.
Qed.

(** A call of [inflate] is refused memory, with no dictionary given.
    Then a dictionary is taken, and the next call goes on. *)
Example plain_and_brought_back :
  ~ rmeets [rfree [1%Z] 64 Z_MEM_ERROR 0 [] true 0 0; Gave xyz true Z_OK false;
            rfree [1%Z] 64 Z_OK 1 [] false 1 0].
Proof.
  intro M.
  apply (r_at_the_last [rfree [1%Z] 64 Z_MEM_ERROR 0 [] true 0 0;
                        Gave xyz true Z_OK false]) in M; [|rbytes_given].
  vm_compute in M. destruct M as [M _]. discriminate M.
Qed.

(** ** The counters

    The runs above report counters of nothing, and are refused for
    that too; each is shown refused by the rule it is there for.  These
    are right in all but a counter. *)
Definition rcounted (given : list Z) (r : Z) (n : nat) (w : list Z)
    (tin tout : nat) : did :=
  Inflated {| given := given; room := 64; how := No_flush; granted := true |}
    {| ret := r; used := n; written := w; asked := false;
       total_in := tin; total_out := tout; adler := 0 |}.

(** The dictionary's bytes are counted as written. *)
Example the_dictionary_counted :
  ~ rmeets [gives; rcounted abc_then_six_back Z_STREAM_END 11 the_data 11 9].
Proof.
  intro M. apply (r_at_the_last [gives]) in M; [|rbytes_given].
  cbn [rstands fold_left rnext gives] in M.
  destruct M as [_ [_ M]]. vm_compute in M. discriminate M.
Qed.

(** After the end, a call that does nothing and counts a byte. *)
Definition rends_counted : did :=
  rcounted abc_then_six_back Z_STREAM_END 11 the_data 11 6.

Example counts_after_the_end :
  ~ rmeets [gives; rends_counted; rcounted [] Z_STREAM_END 0 [] 12 6].
Proof.
  intro M. apply (r_at_the_last [gives; rends_counted]) in M; [|rbytes_given].
  vm_compute in M. destruct M as [_ [_ [_ [_ [M _]]]]]. discriminate M.
Qed.

(** Dead, and a byte is counted. *)
Example dead_and_counts :
  ~ rmeets [Gave xyz false Z_MEM_ERROR true;
            rcounted [] Z_MEM_ERROR 0 [] 1 0].
Proof.
  intro M. apply (r_at_the_last [Gave xyz false Z_MEM_ERROR true]) in M;
    [|rbytes_given].
  vm_compute in M. destruct M as [_ [_ [_ [_ [M _]]]]]. discriminate M.
Qed.

(** And a run that is right in its counters too: where the stream
    stands after it. *)
Example rended_counted :
  rstands [gives; rends_counted] = ROver Z_STREAM_END 11 6.
Proof. vm_compute. reflexivity. Qed.

(** ** What is always done

    Output that waits is not written.  A reader with no part in the
    draft found on 2026-12-28 that a run like this met it.  A call with
    one byte of room uses all the stream and writes one byte.  The next
    is given nothing and has room, and answers that it can do
    nothing. *)
Definition a_raw_byte_of_room : did :=
  rtakes abc_then_six_back 1 No_flush Z_OK 11 [97%Z].

Example raw_gone_one_byte :
  rstands [gives; a_raw_byte_of_room] = RGoing xyz abc_then_six_back [97%Z].
Proof. vm_compute. reflexivity. Qed.

Example raw_output_that_waits_is_not_written :
  ~ rmeets [gives; a_raw_byte_of_room;
            rtakes [] 5 No_flush Z_BUF_ERROR 0 []].
Proof.
  intro M.
  apply (r_at_the_last [gives; a_raw_byte_of_room]) in M; [|rbytes_given].
  rewrite raw_gone_one_byte in M. destruct M as [M _].
  destruct M as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]]]]]]].
  refine (M the_data the_stream _ _ _);
    [discriminate | cbn; lia | reflexivity].
Qed.

(** ** What a call leaves unread

    Obligation 24.  After the dictionary a stream may also stand for
    nothing: a block with fixed codes that holds nothing. *)
Lemma an_empty_stream : raw_after_dict xyz [3; 0]%Z [].
Proof.
  unfold raw_after_dict.
  destruct (DWhole.set_dictionary (DWhole.dstart InflateStream.Raw) xyz true)
    as [[[r asked] s2]|] eqn:E2; [|vm_compute in E2; discriminate].
  pose proof E2 as C2. vm_compute in C2. injection C2 as <- <- <-.
  match type of E2 with _ = Some (_, _, ?s) =>
    destruct (DWhole.dwhole_call s (all_at_once [3; 0]%Z))
      as [[a2 s3]|] eqn:E3; [|vm_compute in E3; discriminate]
  end.
  pose proof E3 as C3. vm_compute in C3. injection C3 as <- <-.
  pose proof (ran_one _ (all_at_once [3; 0]%Z) _ _ (or_intror eq_refl) E3) as R2.
  assert (AB : all_bytes [3; 0]%Z)
    by (repeat (constructor; [unfold is_byte; lia|]); constructor).
  exact (a_raw_run_with_its_dictionary _ _ _ _ _ _ _ E2 R2 AB).
Qed.

(** The stream is given with no room, and the call does nothing.  It
    has left input unread and has not read as far as a byte that it
    must write.  zlib reads the head of the stored block and stops in
    it. *)
Example raw_input_left_with_nothing_settled :
  ~ rmeets [gives; rtakes abc_then_six_back 0 No_flush Z_BUF_ERROR 0 []].
Proof.
  intro M. apply (the_raw_rule (rtakes abc_then_six_back 0 No_flush Z_BUF_ERROR 0 [])) in M;
    [|rbytes_given].
  destruct M as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ M]]]]]]]]]]]]].
  destruct (M (or_intror eq_refl) ltac:(cbn; lia)) as [[b S]|S].
  - specialize (S [3; 0]%Z [] an_empty_stream). cbn in S. discriminate S.
  - destruct (S [3; 0]%Z [] an_empty_stream) as [b [_ N]].
    cbn in N. discriminate N.
Qed.
