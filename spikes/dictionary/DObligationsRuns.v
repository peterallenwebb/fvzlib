(** * Runs that the draft obligations for a dictionary refuse

    A DRAFT.  Each is a way a decoder could break one of the rules for
    a dictionary, as a run of things done to a zlib stream, and a proof
    that [dmeets] does not hold of it.  They show that the text says
    something; they do not show that it says enough. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Adler32.
Require InflateStream.
Require Import DStream DObligations.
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
  destruct M as [_ [M _]]. cbn [ret] in M.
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
