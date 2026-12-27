(** * With no dictionary set, the function with a dictionary is the whole call

    A DRAFT, for step 7 of the design of Milestone 4.  Seen by no
    review.

    [DWhole.v] writes the whole call again, over a state that can hold
    a dictionary.  This file shows that nothing else changed: on calls
    of [inflate] alone it answers as [Whole.v] does, call for call.  So
    what is proven of every run of the whole call holds of every run of
    this one in which no dictionary is set. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream ZlibDecode ZlibDecodeFacts Adler32.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall.
Require Import Whole WholeMeets WholeRaw DWhole.
Require InflateStream.
Import ListNotations.

(** ** The state of the whole call, as the other keeps it *)

Definition upw (w : wrapped (C := shaped (K := fkept)))
  : wrapped (C := dshaped) := (fst w, (snd w, 0)).

Definition dinner_of (u : inner) : dinner :=
  match u with
  | Wrapped w => DWrapped (upw w) None
  | Bare c => DBare c
  end.

Definition dof (s : whole) : dwhole :=
  {| dunder := dinner_of (under s);
     dmade := match win s with Made => true | _ => false end;
     ddead := match win s with No_memory => true | _ => false end;
     din := counted_in s; dout := counted_out s |}.

Lemma dstart_is k : dstart k = dof (start k).
Proof. now destruct k. Qed.

(** ** The wrapper, over the two functions for the data *)

Definition upr (r : option (zstop * wrapped (C := shaped (K := fkept)) * nat * nat))
  : option (zstop * wrapped (C := dshaped) * nat * nat) :=
  match r with
  | Some (stop, w, taken, room) => Some (stop, upw w, taken, room)
  | None => None
  end.

Lemma ddata_up c : ddata (c, 0) = data_f c.
Proof. reflexivity. Qed.

Lemma check_part_same c got given room before :
  check_part ddata (c, 0) got given room before
  = upr (check_part data_f c got given room before).
Proof.
  unfold check_part. destruct (fill 4 got given) as [got' n].
  destruct (length got' <? 4); [reflexivity|].
  rewrite ddata_up.
  now destruct (msb_first got' =? update 1 (data_f c))%Z.
Qed.

Lemma data_part_same c given room before :
  data_part dcall ddata (c, 0) given room before
  = upr (data_part (call_fast zlib_checks as_zlib true) data_f c given room
           before).
Proof.
  unfold data_part, dcall. cbn [fst snd].
  destruct (call_fast zlib_checks as_zlib true c given room)
    as [[[[stop c'] taken] room']|]; [|reflexivity].
  destruct stop; try reflexivity.
  apply check_part_same.
Qed.

Lemma id_part_same c got given room before :
  id_part (C := dshaped) (c, 0) got given room before
  = upr (id_part c got given room before).
Proof.
  unfold id_part. destruct (fill 4 got given) as [got' n].
  now destruct (length got' <? 4).
Qed.

Lemma head_part_same c got given room :
  head_part dcall ddata (c, 0) got given room
  = upr (head_part (call_fast zlib_checks as_zlib true) data_f c got given
           room).
Proof.
  unfold head_part. destruct (fill 2 got given) as [got' n].
  destruct got' as [|cmf [|flg [|x rest]]]; try reflexivity.
  destruct (header_ok cmf flg); [|reflexivity].
  destruct (fdict_set flg); [apply id_part_same | apply data_part_same].
Qed.

Lemma dwrapped_same w given room :
  dwrapped_call (upw w) given room = upr (zlib_wrapped_call_f true w given room).
Proof.
  destruct w as [p c]. unfold dwrapped_call, zlib_wrapped_call_f, upw.
  cbn [fst snd]. unfold wrapped_call.
  destruct p; try reflexivity.
  - apply head_part_same.
  - apply id_part_same.
  - apply data_part_same.
  - apply check_part_same.
Qed.

(** ** One call *)

Lemma enter_none w : enter (DWrapped w None) = DWrapped w None.
Proof. destruct w as [p [c n]]. now destruct p. Qed.

Lemma dstep_same u given room :
  dstep (dinner_of u) given room
  = match step u given room with
    | Some (stop, u', taken) => Some (stop, dinner_of u', taken)
    | None => None
    end.
Proof.
  destruct u as [w|c]; cbn [dinner_of dstep step].
  - rewrite dwrapped_same.
    now destruct (zlib_wrapped_call_f true w given room)
      as [[[[stop w'] taken] room']|].
  - now destruct (call_fast zlib_checks as_zlib true c given room)
      as [[[[stop c'] taken] room']|]; [destruct stop|].
Qed.

Lemma dall_same u : dall (dinner_of u) = data_so_far u.
Proof. destruct u as [[p c]|c]; reflexivity. Qed.

Lemma dwants_same u stop how wrote :
  dwants_window (dinner_of u) stop how wrote = wants_window u stop how wrote.
Proof.
  destruct u as [[p c]|c]; destruct wrote; try reflexivity;
    destruct stop; try reflexivity; now destruct p.
Qed.

Lemma dadler_same u n : dadler_of (dinner_of u) n = adler_of u n.
Proof. destruct u as [[p c]|c]; [|reflexivity]. now destruct p. Qed.

(** **One call of the function with a dictionary, from a state that
    holds none, is the whole call.** *)
Theorem dwhole_call_same s c :
  dwhole_call (dof s) c
  = match whole_call s c with
    | Some (a, s') => Some (a, dof s')
    | None => None
    end.
Proof.
  unfold dwhole_call, whole_call, dadler.
  destruct s as [u w tin tout]. cbn [dof under win counted_in counted_out
    dunder dmade ddead din dout].
  destruct w.
  - (* not asked for *)
    assert (E : enter (dinner_of u) = dinner_of u)
      by (destruct u; [apply enter_none | reflexivity]).
    rewrite E, dstep_same.
    destruct (step u (InflateStream.given c) (InflateStream.room c))
      as [[[stop u'] taken]|]; [|reflexivity].
    cbv zeta. rewrite !dall_same, dwants_same.
    destruct (wants_window u' stop (InflateStream.how c) _) eqn:Ask;
      destruct (InflateStream.granted c); cbn [andb negb orb];
      rewrite ?dadler_same; reflexivity.
  - (* made *)
    assert (E : enter (dinner_of u) = dinner_of u)
      by (destruct u; [apply enter_none | reflexivity]).
    rewrite E, dstep_same.
    destruct (step u (InflateStream.given c) (InflateStream.room c))
      as [[[stop u'] taken]|]; [|reflexivity].
    cbv zeta. rewrite !dall_same. cbn [andb orb].
    rewrite ?dadler_same. reflexivity.
  - (* refused *)
    now rewrite dadler_same.
Qed.

(** ** A run of calls of [inflate], no dictionary set *)

Fixpoint drun (s : dwhole) (cs : list InflateStream.call)
  : option (list InflateStream.event) :=
  match cs with
  | [] => Some []
  | c :: rest =>
      match dwhole_call s c with
      | None => None
      | Some (a, s') =>
          match drun s' rest with
          | None => None
          | Some es => Some ((c, a) :: es)
          end
      end
  end.

Theorem drun_same cs : forall s, drun (dof s) cs = run s cs.
Proof.
  induction cs as [|c rest IH]; intro s; [reflexivity|].
  cbn [drun run]. rewrite dwhole_call_same.
  destruct (whole_call s c) as [[a s']|]; [|reflexivity].
  now rewrite IH.
Qed.

(** **Whatever calls of [inflate] are made, with no dictionary set, the
    function with a dictionary answers each, and the run meets the
    draft obligations and the bound of 1,032.**  For a zlib stream and
    for a raw one. *)
Theorem no_dictionary_set_meets k cs :
  exists es, drun (dstart k) cs = Some es /\
             InflateStream.meets k es /\ InflateStream.expands_within es.
Proof.
  rewrite dstart_is, drun_same. apply every_run_of_either_kind.
Qed.
