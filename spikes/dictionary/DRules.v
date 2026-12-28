(** * The rules for a dictionary, of the function

    A DRAFT, for step 7 of the design of Milestone 4.  Not trusted
    reading, and seen by no review.

    Each rule that was tried against zlib, said here of the function of
    [DWhole.v].  Most hold by the function's text: this file is where
    they can be read one at a time.  It does not say what data a stream
    gives with a dictionary before it: nothing here speaks of the
    trusted text of Deflate. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream ZlibDecode ZlibDecodeFacts Adler32.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall.
Require Import Whole DWhole.
Require InflateStream.
Import ListNotations.

(** ** A zlib stream *)

(** Without a dictionary taken, a call of [inflate] after a request
    asks again: it uses and writes nothing, asks for no memory, and
    [adler] is the identifier. *)
Theorem asks_again s id c call :
  dunder s = DWrapped (ZAsked id, c) None -> ddead s = false ->
  exists a s',
    dwhole_call s call = Some (a, s') /\
    InflateStream.ret a = InflateStream.Z_NEED_DICT /\
    InflateStream.used a = 0 /\ InflateStream.written a = [] /\
    InflateStream.asked a = false /\ InflateStream.adler a = id /\
    dunder s' = dunder s /\ dmade s' = dmade s /\ ddead s' = false /\
    din s' = din s /\ dout s' = dout s.
Proof.
  intros U Dd. unfold dwhole_call. rewrite Dd, U.
  destruct c as [c n]. cbn [enter dstep]. unfold dwrapped_call, wrapped_call.
  cbv zeta. cbn [dall fst]. rewrite skipn_all.
  cbn [dwants_window].
  assert (A : (if dmade s then false else false) = false)
    by now destruct (dmade s).
  rewrite A. cbn [andb].
  do 2 eexists. split; [reflexivity|].
  cbn [InflateStream.ret InflateStream.used InflateStream.written
       InflateStream.asked InflateStream.adler dunder dmade ddead din dout
       ret_of dadler_of length].
  rewrite orb_false_r, !Nat.add_0_r. repeat split; reflexivity.
Qed.

(** [inflateSetDictionary] when no dictionary is asked for: it returns
    [Z_STREAM_ERROR], asks for no memory, and changes nothing. *)
Theorem not_at_a_request s p c have dict granted :
  dunder s = DWrapped (p, c) have -> (forall id, p <> ZAsked id) ->
  set_dictionary s dict granted = Some (Z_STREAM_ERROR, false, s).
Proof.
  intros U N. unfold set_dictionary. rewrite U.
  destruct p; try reflexivity. now elim (N id).
Qed.

(** At a request, a dictionary whose Adler-32 is not the identifier:
    [Z_DATA_ERROR], no memory asked for, and nothing changed.  The
    right one can be given after it. *)
Theorem a_wrong_dictionary s id c have dict granted :
  dunder s = DWrapped (ZAsked id, c) have -> ddead s = false ->
  update 1 dict <> id ->
  set_dictionary s dict granted = Some (InflateStream.Z_DATA_ERROR, false, s).
Proof.
  intros U Dd N. unfold set_dictionary. rewrite U, Dd.
  destruct (update 1 dict =? id)%Z eqn:E; [|reflexivity].
  apply Z.eqb_eq in E. contradiction.
Qed.

(** What was taken since the request, with one more. *)
Definition taken_with (have : option (list Z)) (dict : list Z) : list Z :=
  match have with Some h => h ++ dict | None => dict end.

(** At a request, a dictionary whose Adler-32 is the identifier, with
    the window made or its memory granted: [Z_OK].  It asks for the
    window exactly if the window is not made.  What was taken before it
    since the request is kept, and this one after it.  [adler] is still
    the identifier, and the counters are as they were. *)
Theorem the_right_dictionary s id c have dict granted :
  dunder s = DWrapped (ZAsked id, c) have -> ddead s = false ->
  update 1 dict = id -> dmade s = true \/ granted = true ->
  exists s',
    set_dictionary s dict granted
    = Some (InflateStream.Z_OK, negb (dmade s), s') /\
    dunder s' = DWrapped (ZAsked id, c) (Some (taken_with have dict)) /\
    dmade s' = true /\ ddead s' = false /\ dadler s' = id /\
    din s' = din s /\ dout s' = dout s.
Proof.
  intros U Dd E G. unfold set_dictionary. rewrite U, Dd.
  apply Z.eqb_eq in E. rewrite E. unfold with_window, taken_with.
  destruct (dmade s) eqn:M.
  - eexists. split; [reflexivity|]. cbn. rewrite Dd. now repeat split.
  - destruct G as [G|G]; [discriminate|]. rewrite G.
    eexists. split; [reflexivity|]. cbn. rewrite Dd. now repeat split.
Qed.

(** The window's memory refused while the dictionary is taken:
    [Z_MEM_ERROR], and the stream is dead. *)
Theorem memory_refused_at_a_dictionary s id c have dict :
  dunder s = DWrapped (ZAsked id, c) have -> ddead s = false ->
  update 1 dict = id -> dmade s = false ->
  exists s',
    set_dictionary s dict false = Some (InflateStream.Z_MEM_ERROR, true, s') /\
    ddead s' = true /\ dunder s' = dunder s.
Proof.
  intros U Dd E M. unfold set_dictionary. rewrite U, Dd.
  apply Z.eqb_eq in E. rewrite E. unfold with_window. rewrite M.
  eexists. split; [reflexivity|]. cbn. now rewrite U.
Qed.

(** A dead stream: every call of [inflate] returns [Z_MEM_ERROR] and
    does nothing, and a zlib stream takes no dictionary. *)
Theorem dead_for_good s call :
  ddead s = true ->
  exists a,
    dwhole_call s call = Some (a, s) /\
    InflateStream.ret a = InflateStream.Z_MEM_ERROR /\
    InflateStream.used a = 0 /\ InflateStream.written a = [] /\
    InflateStream.asked a = false.
Proof.
  intro Dd. unfold dwhole_call. rewrite Dd.
  eexists. split; [reflexivity|]. now repeat split.
Qed.

Theorem dead_takes_none s w have dict granted :
  dunder s = DWrapped w have -> ddead s = true ->
  set_dictionary s dict granted = Some (Z_STREAM_ERROR, false, s).
Proof.
  intros U Dd. unfold set_dictionary. rewrite U, Dd.
  destruct w as [p c]. now destruct p.
Qed.

(** After a dictionary is taken, the next call of [inflate] is a call
    in the data, with what was taken before it and none of it counted
    as data.  It does not ask for a dictionary again, and it asks for
    no memory. *)
Theorem goes_on s id c n h call :
  dunder s = DWrapped (ZAsked id, (c, n)) (Some h) -> ddead s = false ->
  dmade s = true ->
  dwhole_call s call
  = dwhole_call {| dunder := DWrapped (ZBody, (seed c h, length h)) None;
                   dmade := true; ddead := false;
                   din := din s; dout := dout s |} call.
Proof.
  intros U Dd M. unfold dwhole_call. rewrite Dd, U, M.
  cbn [ddead dunder dmade din dout enter].
  destruct (dstep _ _ _) as [[[stop u'] taken]|]; [|reflexivity].
  cbv zeta. cbn [andb]. reflexivity.
Qed.

Theorem in_the_data_no_request c n have given room stop u' taken :
  dstep (DWrapped (ZBody, (c, n)) have) given room = Some (stop, u', taken) ->
  stop <> ZDict.
Proof.
  cbn [dstep]. unfold dwrapped_call, wrapped_call, data_part.
  destruct (dcall (c, n) given room) as [[[[rs c'] t] room']|]; [|discriminate].
  destruct rs.
  - unfold check_part. destruct (fill 4 [] (skipn t given)) as [got' k].
    destruct (length got' <? 4); [intro H; injection H as <- _ _; discriminate|].
    destruct (msb_first got' =? update 1 (ddata c'))%Z;
      intro H; injection H as <- _ _; discriminate.
  - intro H; injection H as <- _ _; discriminate.
  - intro H; injection H as <- _ _; discriminate.
  - intro H; injection H as <- _ _; discriminate.
Qed.

(** ** What a dictionary is, to the function for the data *)

(** A dictionary stands after the data so far, as if it had been
    written. *)
Theorem seed_data c dict : data_f (seed c dict) = data_f c ++ dict.
Proof.
  destruct c as [[[[[p [newest n]] pend] far] held] refused].
  cbn [seed data_f]. rewrite !rev_append_rev, !app_nil_r.
  now rewrite rev_app_distr, rev_involutive.
Qed.

(** When a zlib stream goes on after its dictionaries, none of the
    data is written yet: the check value and [adler] are of the data
    alone. *)
Theorem no_data_yet h : ddata (seed shaped_start_f h, length h) = [].
Proof.
  unfold ddata. cbn [fst snd]. rewrite seed_data.
  change (data_f shaped_start_f) with (@nil Z). cbn [app].
  apply skipn_all.
Qed.

(** ** A raw stream *)

(** A raw stream takes a dictionary whenever no data waits for room and
    no copy waits to be refused, whatever the bytes: [Z_OK], and the window is
    asked for exactly if it is not made.  It stands after the data so
    far.  This holds of a stream that has ended, and of a dead one,
    which stays dead. *)
Theorem a_raw_stream_takes_one s c dict granted :
  dunder s = DBare c -> can_seed c = true ->
  dmade s = true \/ granted = true ->
  exists s',
    set_dictionary s dict granted
    = Some (InflateStream.Z_OK, negb (dmade s), s') /\
    dunder s' = DBare (seed c dict) /\ dmade s' = true /\
    ddead s' = ddead s /\ din s' = din s /\ dout s' = dout s.
Proof.
  intros U Cs G. unfold set_dictionary. rewrite U, Cs. unfold with_window.
  destruct (dmade s) eqn:M.
  - eexists. split; [reflexivity|]. now repeat split.
  - destruct G as [G|G]; [discriminate|]. rewrite G.
    eexists. split; [reflexivity|]. now repeat split.
Qed.

Theorem a_raw_stream_refused_memory s c dict :
  dunder s = DBare c -> can_seed c = true -> dmade s = false ->
  exists s',
    set_dictionary s dict false = Some (InflateStream.Z_MEM_ERROR, true, s') /\
    ddead s' = true /\ dunder s' = dunder s.
Proof.
  intros U Cs M. unfold set_dictionary. rewrite U, Cs. unfold with_window.
  rewrite M. eexists. split; [reflexivity|]. cbn. now rewrite U.
Qed.

(** A live raw stream where data waits, or a copy from too far back
    waits to be refused: the function answers nothing. *)
Theorem a_live_raw_stream_with_data_waiting s c dict granted :
  dunder s = DBare c -> can_seed c = false ->
  ddead s = false -> snd c = false ->
  set_dictionary s dict granted = None.
Proof.
  intros U Cs Dd F. unfold set_dictionary. rewrite U, Cs.
  assert (X : ddead s || snd c = false) by (rewrite Dd, F; reflexivity).
  try rewrite X. reflexivity.
Qed.

(** A raw stream that has failed for good takes a dictionary where
    data waits too.  Nothing of the stream changes but the window,
    which is made if it is not: the stream stays as it failed. *)
Theorem a_failed_raw_stream_takes_one s c dict granted :
  dunder s = DBare c -> can_seed c = false ->
  ddead s = true \/ snd c = true ->
  dmade s = true \/ granted = true ->
  exists s',
    set_dictionary s dict granted
    = Some (InflateStream.Z_OK, negb (dmade s), s') /\
    dunder s' = DBare c /\ dmade s' = true /\
    ddead s' = ddead s /\ din s' = din s /\ dout s' = dout s.
Proof.
  intros U Cs F G. unfold set_dictionary. rewrite U, Cs.
  assert (X : ddead s || snd c = true)
    by (destruct F as [-> | ->]; [reflexivity | apply orb_true_r]).
  rewrite X. unfold with_window.
  destruct (dmade s) eqn:M.
  - eexists. split; [reflexivity|]. now repeat split.
  - destruct G as [G|G]; [discriminate|]. rewrite G.
    eexists. split; [reflexivity|]. now repeat split.
Qed.

(** ** Runs, computed *)

(** A call of [inflate], or of [inflateSetDictionary].
    [Inflate_refused] is a call of [inflate] whose request for memory,
    if it makes one, is refused. *)
Inductive op : Type :=
| Inflate (given : list Z) (room : nat)
| Inflate_refused (given : list Z) (room : nat)
| Set_dictionary (dict : list Z) (granted : bool).

(** What each gave: the return value, and for [inflate] the bytes used
    and the bytes written. *)
Fixpoint play (s : dwhole) (ops : list op) : option (list (Z * Z * list Z)) :=
  match ops with
  | [] => Some []
  | Inflate given room :: rest =>
      match dwhole_call s {| InflateStream.given := given;
                             InflateStream.room := room;
                             InflateStream.how := InflateStream.No_flush;
                             InflateStream.granted := true |} with
      | None => None
      | Some (a, s') =>
          match play s' rest with
          | None => None
          | Some out =>
              Some ((InflateStream.ret a, Z.of_nat (InflateStream.used a),
                     InflateStream.written a) :: out)
          end
      end
  | Inflate_refused given room :: rest =>
      match dwhole_call s {| InflateStream.given := given;
                             InflateStream.room := room;
                             InflateStream.how := InflateStream.No_flush;
                             InflateStream.granted := false |} with
      | None => None
      | Some (a, s') =>
          match play s' rest with
          | None => None
          | Some out =>
              Some ((InflateStream.ret a, Z.of_nat (InflateStream.used a),
                     InflateStream.written a) :: out)
          end
      end
  | Set_dictionary dict granted :: rest =>
      match set_dictionary s dict granted with
      | None => None
      | Some (ret, _, s') =>
          match play s' rest with
          | None => None
          | Some out => Some ((ret, 0%Z, []) :: out)
          end
      end
  end.

(** A zlib stream whose header names the dictionary [abcdef], and whose
    data is one copy of three bytes from nine back: further back than
    one dictionary reaches.  Its check value is that of [def]. *)
Definition names_abcdef : list Z :=
  [120; 187; 8; 30; 2; 86; 3; 50; 0; 2; 95; 1; 48]%Z.
Definition abcdef : list Z := [97; 98; 99; 100; 101; 102]%Z.
Definition the_rest : list Z := skipn 6 names_abcdef.

(** Given once, the copy reaches too far back: bad data. *)
Example given_once :
  play (dstart InflateStream.Zlib_wrapped)
    [Inflate names_abcdef 64; Set_dictionary abcdef true; Inflate the_rest 64]
  = Some [(2, 6, []); (0, 0, []); (-3, 3, [])]%Z.
Proof. vm_compute. reflexivity. Qed.

(** Given twice, both stand before the data, and the stream ends with
    [def]. *)
Example given_twice :
  play (dstart InflateStream.Zlib_wrapped)
    [Inflate names_abcdef 64; Set_dictionary abcdef true;
     Set_dictionary abcdef true; Inflate the_rest 64]
  = Some [(2, 6, []); (0, 0, []); (0, 0, []); (1, 7, [100; 101; 102])]%Z.
Proof. vm_compute. reflexivity. Qed.

(** A wrong dictionary is refused and the request stands; the right
    one is then taken.  Before the request, and after the stream has
    gone on, none is taken. *)
Example a_wrong_one_then_the_right_one :
  play (dstart InflateStream.Zlib_wrapped)
    [Set_dictionary abcdef true; Inflate names_abcdef 64;
     Set_dictionary [97%Z] true; Inflate the_rest 64;
     Set_dictionary abcdef true; Set_dictionary abcdef true;
     Inflate the_rest 64; Set_dictionary abcdef true]
  = Some [(-2, 0, []); (2, 6, []); (-3, 0, []); (2, 0, []);
          (0, 0, []); (0, 0, []); (1, 7, [100; 101; 102]); (-2, 0, [])]%Z.
Proof. vm_compute. reflexivity. Qed.

(** The window's memory refused when the dictionary is given: the
    stream is dead. *)
Example memory_refused :
  play (dstart InflateStream.Zlib_wrapped)
    [Inflate names_abcdef 64; Set_dictionary abcdef false;
     Inflate the_rest 64; Set_dictionary abcdef true]
  = Some [(2, 6, []); (-4, 0, []); (-4, 0, []); (-2, 0, [])]%Z.
Proof. vm_compute. reflexivity. Qed.

(** A raw stream: [abc] in a stored block, then a copy of three bytes
    from six back.  Alone, the copy reaches too far back.  With [XYZ]
    given first, the copy gives [XYZ].  With [XYZ] given after the
    stored block, the copy gives [abc]: the dictionary stands after
    what was written. *)
Definition abc_then_six_back : list Z :=
  [0; 3; 0; 252; 255; 97; 98; 99; 3; 146; 0]%Z.

Example a_raw_stream_alone :
  play (dstart InflateStream.Raw) [Inflate abc_then_six_back 64]
  = Some [(-3, 10, [97; 98; 99])]%Z.
Proof. vm_compute. reflexivity. Qed.

Example a_raw_stream_given_one_between :
  play (dstart InflateStream.Raw)
    [Inflate (firstn 8 abc_then_six_back) 64; Set_dictionary [88; 89; 90]%Z true;
     Inflate (skipn 8 abc_then_six_back) 64]
  = Some [(0, 8, [97; 98; 99]); (0, 0, []); (1, 3, [97; 98; 99])]%Z.
Proof. vm_compute. reflexivity. Qed.

Example a_raw_stream_given_one_first :
  play (dstart InflateStream.Raw)
    [Set_dictionary [88; 89; 90]%Z true; Inflate abc_then_six_back 64]
  = Some [(0, 0, []); (1, 11, [97; 98; 99; 88; 89; 90])]%Z.
Proof. vm_compute. reflexivity. Qed.

(** A copy that the room has cut: the function answers nothing for a
    dictionary given then. *)
Example a_cut_copy_is_left_out :
  play (dstart InflateStream.Raw)
    [Set_dictionary [88; 89; 90]%Z true; Inflate abc_then_six_back 4;
     Set_dictionary [88; 89; 90]%Z true]
  = None.
Proof. vm_compute. reflexivity. Qed.

(** ** Runs from the review of 2026-12-27

    Each is a run of pristine zlib that the review made, and
    [dtrial.py] has it as a script. *)

(** A literal that waits for room: the function answers nothing for a
    dictionary given then.  zlib takes the dictionary and then writes
    the literal. *)
Example a_literal_that_waits_is_left_out :
  play (dstart InflateStream.Raw)
    [Inflate [115; 4; 0]%Z 0; Set_dictionary [88%Z] true]
  = None.
Proof. vm_compute. reflexivity. Qed.

(** A copy from too far back that waits to be refused: the function
    answers nothing for a dictionary given then.  zlib takes the
    dictionary, and the copy then reaches it. *)
Example a_far_copy_that_waits_is_left_out :
  play (dstart InflateStream.Raw)
    [Inflate abc_then_six_back 3; Set_dictionary [88; 89; 90]%Z true]
  = None.
Proof. vm_compute. reflexivity. Qed.

(** The same copy, refused by a call that has room.  The stream then
    takes a dictionary, and still answers [Z_DATA_ERROR]. *)
Example a_dictionary_after_bad_data :
  play (dstart InflateStream.Raw)
    [Inflate abc_then_six_back 3; Inflate (skipn 10 abc_then_six_back) 1;
     Set_dictionary [88; 89; 90]%Z true;
     Inflate (skipn 10 abc_then_six_back) 64]
  = Some [(0, 10, [97; 98; 99]); (-3, 0, []); (0, 0, []); (-3, 0, [])]%Z.
Proof. vm_compute. reflexivity. Qed.

(** A raw stream of one letter and a copy of twenty, with room for one
    byte, and the window refused: the stream is dead with the copy cut.
    It takes a dictionary, for which the window is then made, and stays
    dead. *)
Example a_dead_stream_with_a_copy_cut :
  play (dstart InflateStream.Raw)
    [Inflate_refused [115; 148; 6; 0]%Z 1; Set_dictionary [88; 89]%Z true;
     Inflate [0%Z] 8]
  = Some [(-4, 3, [65]); (0, 0, []); (-4, 0, [])]%Z.
Proof. vm_compute. reflexivity. Qed.
