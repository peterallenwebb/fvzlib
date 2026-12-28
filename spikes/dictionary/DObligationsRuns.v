(** * Runs that the draft obligations for a dictionary refuse

    A DRAFT.  Each is a way a decoder could break one of the rules for
    a dictionary, as a run of things done to a zlib stream, and a proof
    that [dmeets] does not hold of it.  They show that the text says
    something; they do not show that it says enough.

    The first eight are of the rules for [inflateSetDictionary].  The
    eleven after them are of the rules for a call of [inflate] after a
    dictionary is taken, which the draft as first written let by. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Adler32.
Require InflateStream.
Require Import DStream DObligations DExample.
Import ListNotations.
Import InflateStream.

Definition abcdef : list Z := [97; 98; 99; 100; 101; 102]%Z.
Definition id_abcdef : Z := 136184406%Z.

Example the_identifier : adler32 abcdef = id_abcdef.
Proof. vm_compute. reflexivity. Qed.

(** A header that names the dictionary [abcdef]: six bytes. *)
Definition header : list Z := [120; 187; 8; 30; 2; 86]%Z.

Definition a_call (given : list Z) : call :=
  {| given := given; room := 64; how := No_flush; granted := true |}.

(** The call that reads the header and asks for the dictionary. *)
Definition asks : did :=
  Inflated (a_call header)
    {| ret := Z_NEED_DICT; used := 6; written := []; asked := false;
       total_in := 6; total_out := 0; adler := id_abcdef |}.

Definition says (given : list Z) (r : Z) : did :=
  Inflated (a_call given)
    {| ret := r; used := 0; written := []; asked := false;
       total_in := 6; total_out := 0; adler := id_abcdef |}.

Ltac bytes_given :=
  let d := fresh "d" in let H := fresh "H" in
  intros d H; cbn in H;
  repeat (destruct H as [<-|H]; [cbn; repeat constructor; lia|]);
  contradiction.

(** The rule at the last thing done of a run. *)
Lemma at_the_last t d :
  dmeets (t ++ [d]) -> (forall d', In d' (t ++ [d]) -> given_bytes d') ->
  rule (stands t) d.
Proof. intros [H _] B. exact (H t d [] eq_refl B). Qed.

(** D1.  A dictionary taken before any request. *)
Example taken_before_a_request :
  ~ dmeets [Gave abcdef true Z_OK true].
Proof.
  intro M. apply (at_the_last []) in M; [|bytes_given].
  cbn in M. destruct M as [M _]. discriminate M.
Qed.

(** D2.  A dictionary with another Adler-32, taken. *)
Example another_dictionary_taken :
  ~ dmeets [asks; Gave [97%Z] true Z_OK true].
Proof.
  intro M. apply (at_the_last [asks]) in M; [|bytes_given].
  vm_compute in M. destruct M as [M _]. discriminate M.
Qed.

(** D0.  With none taken, a call of [inflate] that does not ask again. *)
Example does_not_ask_again :
  ~ dmeets [asks; says [] Z_BUF_ERROR].
Proof.
  intro M. apply (at_the_last [asks]) in M; [|bytes_given].
  vm_compute in M. destruct M as [M _]. discriminate M.
Qed.

(** D3.  The right dictionary, with memory granted, refused. *)
Example the_right_one_refused :
  ~ dmeets [asks; Gave abcdef true Z_DATA_ERROR false].
Proof.
  intro M. apply (at_the_last [asks]) in M; [|bytes_given].
  vm_compute in M. destruct M as [M _]. discriminate M.
Qed.

(** D5.  Memory refused, and the dictionary taken all the same. *)
Example taken_without_memory :
  ~ dmeets [asks; Gave abcdef false Z_OK true].
Proof.
  intro M. apply (at_the_last [asks]) in M; [|bytes_given].
  vm_compute in M. destruct M as [_ M]. discriminate M.
Qed.

(** D5.  After memory was refused, a call of [inflate] that goes on. *)
Example goes_on_when_dead :
  ~ dmeets [asks; Gave abcdef false Z_MEM_ERROR true; says [] Z_BUF_ERROR].
Proof.
  intro M.
  apply (at_the_last [asks; Gave abcdef false Z_MEM_ERROR true]) in M;
    [|bytes_given].
  vm_compute in M. destruct M as [M _]. discriminate M.
Qed.

(** Where the stream stands once [abcdef] is taken, and once a call of
    [inflate] has followed. *)
Example one_taken :
  stands [asks; Gave abcdef true Z_OK true] = Asked id_abcdef (Some abcdef).
Proof. vm_compute. reflexivity. Qed.

Example gone_on :
  stands [asks; Gave abcdef true Z_OK true; says [] Z_BUF_ERROR]
  = Going abcdef [] [].
Proof. vm_compute. reflexivity. Qed.

(** D4.  A dictionary is taken, and [inflate] asks for one again. *)
Example asks_after_one_is_taken :
  ~ dmeets [asks; Gave abcdef true Z_OK true; says [] Z_NEED_DICT].
Proof.
  intro M.
  apply (at_the_last [asks; Gave abcdef true Z_OK true]) in M;
    [|bytes_given].
  rewrite one_taken in M. unfold says in M. cbn [rule] in M.
  destruct M as [[_ [M _]] _]. cbn [ret] in M.
  destruct M as [M|[M|[M|M]]]; discriminate M.
Qed.

(** D1.  The stream has gone on, and a dictionary is taken again. *)
Example taken_after_it_went_on :
  ~ dmeets [asks; Gave abcdef true Z_OK true; says [] Z_BUF_ERROR;
            Gave abcdef true Z_OK false].
Proof.
  intro M.
  apply (at_the_last [asks; Gave abcdef true Z_OK true; says [] Z_BUF_ERROR])
    in M; [|bytes_given].
  rewrite gone_on in M. cbn [rule] in M.
  destruct M as [M _]. discriminate M.
Qed.

(** D7, as the text has it.  A dictionary that is refused leaves the
    stream where it stood: after it the right one is still to be
    taken, with success. *)
Example refused_changes_nothing :
  stands [asks; Gave [97%Z] true Z_DATA_ERROR false] = stands [asks].
Proof. vm_compute. reflexivity. Qed.

(** ** After a dictionary is taken: the rules that the obligations
    without a dictionary have, said again

    The stream is that of [DExample.v]: after the dictionary [abcdef],
    ten bytes that stand for [defabc]. *)
Definition takes (given : list Z) (rm : nat) (f : flush) (r : Z) (n : nat)
    (w : list Z) : did :=
  Inflated {| given := given; room := rm; how := f; granted := true |}
    {| ret := r; used := n; written := w; asked := false;
       total_in := 0; total_out := 0; adler := 0 |}.

Definition taken_ : list did := [asks; Gave abcdef true Z_OK true].

(** The whole stream in one call. *)
Definition ends : did :=
  takes example_body 64 No_flush Z_STREAM_END 10 example_data.

(** A call that refuses. *)
Definition refuses : did := takes [7%Z] 64 No_flush Z_DATA_ERROR 1 [].

Example ended : stands (taken_ ++ [ends]) = Over Z_STREAM_END 0 0 0.
Proof. vm_compute. reflexivity. Qed.

Example refused : stands (taken_ ++ [refuses]) = Over Z_DATA_ERROR 0 0 0.
Proof. vm_compute. reflexivity. Qed.

(** Over.  After the end, a call that uses a byte and writes one. *)
Example goes_on_after_the_end :
  ~ dmeets (taken_ ++ [ends; takes [0%Z] 64 No_flush Z_OK 1 [65%Z]]).
Proof.
  intro M. apply (at_the_last (taken_ ++ [ends])) in M; [|bytes_given].
  rewrite ended in M. cbn in M. destruct M as [M _]. discriminate M.
Qed.

(** Over.  After a refusal, a call that goes on. *)
Example goes_on_after_a_refusal :
  ~ dmeets (taken_ ++ [refuses; takes [0%Z] 64 No_flush Z_OK 1 [65%Z]]).
Proof.
  intro M. apply (at_the_last (taken_ ++ [refuses])) in M; [|bytes_given].
  rewrite refused in M. cbn in M. destruct M as [M _]. discriminate M.
Qed.

(** Over.  After the end, a dictionary that is taken. *)
Example taken_after_the_end :
  ~ dmeets (taken_ ++ [ends; Gave abcdef true Z_OK false]).
Proof.
  intro M. apply (at_the_last (taken_ ++ [ends])) in M; [|bytes_given].
  rewrite ended in M. cbn in M. destruct M as [M _]. discriminate M.
Qed.

(** The rule for one call after the dictionary is taken. *)
Lemma the_data_rule d :
  dmeets (taken_ ++ [d]) ->
  (forall d', In d' (taken_ ++ [d]) -> given_bytes d') ->
  match d with
  | Inflated c a => in_the_data abcdef [] [] c a
  | Gave _ _ _ _ => True
  end.
Proof.
  intros M B. apply (at_the_last taken_) in M; [|exact B].
  unfold taken_ in M. rewrite one_taken in M.
  destruct d; [exact (proj1 M) | exact I].
Qed.

(** The flush value.  [Z_OK] with [Z_FINISH]. *)
Example ok_with_finish :
  ~ dmeets (taken_ ++ [takes [] 64 Finish Z_OK 0 []]).
Proof.
  intro M. apply the_data_rule in M; [|bytes_given].
  destruct M as [_ [_ [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]]]].
  cbn in M. exact (M eq_refl).
Qed.

(** The flush value.  [Z_OK] with nothing used and nothing written. *)
Example ok_with_nothing_done :
  ~ dmeets (taken_ ++ [takes [] 64 No_flush Z_OK 0 []]).
Proof.
  intro M. apply the_data_rule in M; [|bytes_given].
  destruct M as [_ [_ [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]]]].
  cbn in M. destruct M as [M _]. destruct (M eq_refl) as [X|X];
    [lia | exact (X eq_refl)].
Qed.

(** The flush value.  [Z_BUF_ERROR] with a byte used. *)
Example buffer_error_with_a_byte_used :
  ~ dmeets (taken_ ++ [takes [3%Z] 64 No_flush Z_BUF_ERROR 1 []]).
Proof.
  intro M. apply the_data_rule in M; [|bytes_given].
  destruct M as [_ [_ [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]]]].
  cbn in M. destruct M as [_ M]. destruct (M eq_refl) as [X _].
  discriminate X.
Qed.

(** Where a call stops.  [Z_OK] with input left and room left. *)
Example stops_with_input_and_room :
  ~ dmeets (taken_ ++ [takes [3%Z; 162%Z] 64 No_flush Z_OK 1 []]).
Proof.
  intro M. apply the_data_rule in M; [|bytes_given].
  destruct M as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]]]]]]].
  cbn in M. destruct (M (or_introl eq_refl)) as [X|X]; discriminate X.
Qed.

(** A whole stream with a byte after it, and room: refused. *)
Example refused_for_a_byte_after_it :
  ~ dmeets (taken_ ++ [takes (example_body ++ [0%Z]) 64 No_flush
                         Z_DATA_ERROR 11 []]).
Proof.
  intro M. apply the_data_rule in M; [|bytes_given].
  destruct M as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]]]]]]]].
  destruct (M example_body [0%Z] example_data eq_refl example_is_a_body
              ltac:(cbn; lia)) as [X _].
  discriminate X.
Qed.

(** Never past the end.  The stream ends, with the byte after it used
    as well. *)
Example a_byte_past_the_end :
  ~ dmeets (taken_ ++ [takes (example_body ++ [0%Z]) 64 No_flush
                         Z_STREAM_END 11 example_data]).
Proof.
  intro M. apply the_data_rule in M; [|bytes_given].
  destruct M as [_ [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]]].
  pose proof (M 10 example_data ltac:(cbn; lia) example_is_a_body) as X.
  discriminate X.
Qed.

(** The data whatever the check.  The check is wrong, and other data is
    written with the refusal. *)
Example other_data_with_a_wrong_check :
  ~ dmeets (taken_ ++ [takes (firstn 6 example_body ++ [0; 0; 0; 0]%Z) 64
                         No_flush Z_DATA_ERROR 10
                         [98; 98; 98; 98; 98; 98]%Z]).
Proof.
  intro M. apply the_data_rule in M; [|bytes_given].
  destruct M as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]]]]].
  assert (Da : data_after abcdef
                 (firstn 6 example_body ++ [0; 0; 0; 0]%Z) example_data
                 [0; 0; 0; 0]%Z).
  { exists (firstn 6 example_body). split; [reflexivity|].
    split; [exact example_is_data | repeat constructor; lia]. }
  destruct (M [] example_data [0; 0; 0; 0]%Z Da) as [rest X].
  discriminate X.
Qed.

(** The check comes last.  All the stream's bytes are used, the check
    with them, and half the data is written. *)
Example the_check_before_the_data :
  ~ dmeets (taken_ ++ [takes example_body 3 No_flush Z_OK 10
                         [100; 101; 102]%Z]).
Proof.
  intro M. apply the_data_rule in M; [|bytes_given].
  destruct M as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]]]]]].
  assert (Da : data_after abcdef example_body example_data [8; 57; 2; 86]%Z).
  { exists (firstn 6 example_body). split; [reflexivity|].
    split; [exact example_is_data | repeat constructor; lia]. }
  destruct (M example_data [8; 57; 2; 86]%Z Da) as [X _].
  specialize (X ltac:(discriminate)). discriminate X.
Qed.

(** ** The counters

    The runs above report counters of nothing, and are refused for
    that too; each is shown refused by the rule it is there for.  These
    are right in all but a counter. *)
Definition counted (given : list Z) (rm : nat) (r : Z) (n : nat) (w : list Z)
    (tin tout : nat) (ad : Z) : did :=
  Inflated {| given := given; room := rm; how := No_flush; granted := true |}
    {| ret := r; used := n; written := w; asked := false;
       total_in := tin; total_out := tout; adler := ad |}.

Lemma the_counters_rule d :
  dmeets (taken_ ++ [d]) ->
  (forall d', In d' (taken_ ++ [d]) -> given_bytes d') ->
  match d with
  | Inflated c a => the_counters [] [] c a
  | Gave _ _ _ _ => True
  end.
Proof.
  intros M B. apply (at_the_last taken_) in M; [|exact B].
  unfold taken_ in M. rewrite one_taken in M.
  destruct d; [exact (proj2 M) | exact I].
Qed.

(** The six bytes of the header are not counted in [total_in]. *)
Example the_header_not_counted :
  ~ dmeets (taken_ ++ [counted example_body 64 Z_STREAM_END 10 example_data
                         10 6 (adler32 example_data)]).
Proof.
  intro M. apply the_counters_rule in M; [|bytes_given].
  destruct M as [M _]. vm_compute in M. discriminate M.
Qed.

(** [adler] takes in the dictionary as well as the data. *)
Example the_dictionary_counted_in_adler :
  ~ dmeets (taken_ ++ [counted example_body 64 Z_STREAM_END 10 example_data
                         16 6 (adler32 (abcdef ++ example_data))]).
Proof.
  intro M. apply the_counters_rule in M; [|bytes_given].
  destruct M as [_ [_ M]]. vm_compute in M. discriminate M.
Qed.

(** After the end, a call that does nothing and counts a byte. *)
Definition ends_counted : did :=
  counted example_body 64 Z_STREAM_END 10 example_data
    16 6 (adler32 example_data).

Example counts_after_the_end :
  ~ dmeets (taken_ ++ [ends_counted;
                       counted [] 64 Z_STREAM_END 0 [] 17 6
                         (adler32 example_data)]).
Proof.
  intro M. apply (at_the_last (taken_ ++ [ends_counted])) in M;
    [|bytes_given].
  vm_compute in M. destruct M as [_ [_ [_ [_ [M _]]]]]. discriminate M.
Qed.

(** At a request, [inflate] asks again and counts a byte. *)
Example asks_again_and_counts :
  ~ dmeets [asks;
            Inflated (a_call [])
              {| ret := Z_NEED_DICT; used := 0; written := []; asked := false;
                 total_in := 7; total_out := 0; adler := id_abcdef |}].
Proof.
  intro M. apply (at_the_last [asks]) in M; [|bytes_given].
  vm_compute in M. destruct M as [_ [_ [_ [_ [_ [M _]]]]]]. discriminate M.
Qed.

(** Dead, and the counters are as if nothing had been read. *)
Example dead_and_counts_nothing :
  ~ dmeets [asks; Gave abcdef false Z_MEM_ERROR true;
            Inflated (a_call [])
              {| ret := Z_MEM_ERROR; used := 0; written := []; asked := false;
                 total_in := 0; total_out := 0; adler := id_abcdef |}].
Proof.
  intro M. apply (at_the_last [asks; Gave abcdef false Z_MEM_ERROR true]) in M;
    [|bytes_given].
  vm_compute in M. destruct M as [_ [_ [_ [_ [M _]]]]]. discriminate M.
Qed.

(** And a run that is right in its counters too is not refused by
    them: where the stream stands after it. *)
Example ended_counted :
  stands (taken_ ++ [ends_counted])
  = Over Z_STREAM_END 16 6 (adler32 example_data).
Proof. vm_compute. reflexivity. Qed.

(** ** What is always done

    A reader with no part in the draft found on 2026-12-28 that runs
    like these met it: a decoder that lets a wrong check by, or keeps
    data back.  The rules that refuse them are obligations 21, 22 and
    13 of the text without a dictionary, said again. *)

(** A wrong check is not refused.  The stream is given with the last
    byte of its check wrong, and room: all is used, the data is
    written, and the call returns [Z_OK]. *)
Example a_wrong_check_is_not_refused :
  ~ dmeets (taken_ ++ [takes (firstn 6 example_body ++ [8; 57; 2; 87]%Z) 64
                         No_flush Z_OK 10 example_data]).
Proof.
  intro M. apply the_data_rule in M; [|bytes_given].
  destruct M as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]]]]]]]]].
  assert (Da : data_after abcdef
                 ([] ++ firstn 10 (firstn 6 example_body ++ [8; 57; 2; 87]%Z))
                 example_data [8; 57; 2; 87]%Z).
  { exists (firstn 6 example_body). split; [reflexivity|].
    split; [exact example_is_data | repeat constructor; lia]. }
  destruct (M 10 example_data [8; 57; 2; 87]%Z Da eq_refl
              ltac:(intro X; vm_compute in X; discriminate X)
              ltac:(cbn; lia)) as [X _].
  discriminate X.
Qed.

(** The data is kept back.  All the Deflate data is given, and no byte
    of the check, with room: all is used and nothing is written. *)
Example the_data_is_kept_back :
  ~ dmeets (taken_ ++ [takes (firstn 6 example_body) 64 No_flush Z_OK 6 []]).
Proof.
  intro M. apply the_data_rule in M; [|bytes_given].
  destruct M
    as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]]]]]]]]]].
  assert (Da : data_after abcdef ([] ++ firstn 6 example_body) example_data
                 []).
  { exists (firstn 6 example_body). split; [reflexivity|].
    split; [exact example_is_data | constructor]. }
  destruct (M example_data [] Da ltac:(cbn; lia) ltac:(cbn; lia))
    as [_ [X _]].
  discriminate X.
Qed.

(** A check that is cut short is refused at its first byte, which is
    wrong.  zlib waits for the four. *)
Example a_short_check_is_refused_early :
  ~ dmeets (taken_ ++ [takes (firstn 6 example_body ++ [9%Z]) 64 No_flush
                         Z_DATA_ERROR 7 example_data]).
Proof.
  intro M. apply the_data_rule in M; [|bytes_given].
  destruct M
    as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]]]]]]]]]].
  assert (Da : data_after abcdef ([] ++ (firstn 6 example_body ++ [9%Z]))
                 example_data [9%Z]).
  { exists (firstn 6 example_body). split; [reflexivity|].
    split; [exact example_is_data | repeat constructor; lia]. }
  destruct (M example_data [9%Z] Da ltac:(cbn; lia) ltac:(cbn; lia))
    as [_ [_ [X|X]]]; discriminate X.
Qed.

(** Output that waits is not written.  A call with one byte of room
    uses all the Deflate data and writes one byte.  The next is given
    nothing and has room, and answers that it can do nothing. *)
Definition a_byte_of_room : did :=
  takes (firstn 6 example_body) 1 No_flush Z_OK 6 [100%Z].

Example gone_one_byte :
  stands (taken_ ++ [a_byte_of_room])
  = Going abcdef (firstn 6 example_body) [100%Z].
Proof. vm_compute. reflexivity. Qed.

Example output_that_waits_is_not_written :
  ~ dmeets (taken_ ++ [a_byte_of_room;
                       takes [] 5 No_flush Z_BUF_ERROR 0 []]).
Proof.
  intro M.
  apply (at_the_last (taken_ ++ [a_byte_of_room])) in M; [|bytes_given].
  rewrite gone_one_byte in M. destruct M as [M _].
  destruct M
    as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [M _]]]]]]]]]]]]]]]]].
  assert (Da : data_after abcdef (firstn 6 example_body) example_data []).
  { exists (firstn 6 example_body). split; [reflexivity|].
    split; [exact example_is_data | constructor]. }
  refine (M example_data [] Da _ _ _);
    [discriminate | cbn; lia | reflexivity].
Qed.

(** ** What a call leaves unread

    Obligation 24, which the draft did not say after a dictionary until
    the obligations of the text without one were gone through by
    number.

    The rest of the stream is given with no room, and the call does
    nothing.  It has left input unread and has not read as far as a
    byte that it must write: after the dictionary a stream may stand
    for [defabc], as this one does, or for nothing, as [empty_body]
    does.  zlib reads on until it has a byte to write. *)
Example input_left_with_nothing_settled :
  ~ dmeets (taken_ ++ [takes example_body 0 No_flush Z_BUF_ERROR 0 []]).
Proof.
  intro M. apply the_data_rule in M; [|bytes_given].
  destruct M
    as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ M]]]]]]]]]]]]]]]]].
  destruct (M (or_intror eq_refl) ltac:(cbn; lia)) as [[b S]|S].
  - specialize (S empty_body [] empty_is_a_body). cbn in S. discriminate S.
  - destruct (S empty_body [] empty_is_a_body) as [b [_ N]].
    cbn in N. discriminate N.
Qed.
