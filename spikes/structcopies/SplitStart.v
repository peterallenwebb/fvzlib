(** * VST's first check and its start, on the three functions split

    The contracts of [inflate] and [inflateBack] here say nothing: they
    are there so that the tactic has one to start from.  No goal in this
    file is proven, and each trial is given up after the start. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade.
Require inflate_clight infback_clight inftrees_clight.

(** VST's first check accepts each of the three, and no copy is left. *)
Example split_accepted :
  (verdict_of (fn_body f_inflate_table_split),
   verdict_of (fn_body f_inflate_split),
   verdict_of (fn_body f_inflateBack_split),
   (count copies (fn_body f_inflate_table_split)
    + count copies (fn_body f_inflate_split)
    + count copies (fn_body f_inflateBack_split))%Z)
  = (Accepted, Accepted, Accepted, 0%Z).
Proof. vm_compute. reflexivity. Qed.

Module Inflate.
  Import inflate_clight.
  #[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
  Definition Vprog : varspecs. mk_varspecs prog. Defined.

  Definition inflate_spec : ident * funspec :=
   DECLARE _inflate
    WITH strm : val, flush : Z
    PRE [ tptr (Tstruct _z_stream_s noattr), tint ]
      PROP () PARAMS (strm; Vint (Int.repr flush)) SEP ()
    POST [ tint ]
      EX r : Z, PROP () RETURN (Vint (Int.repr r)) SEP ().

  (** [inflate] with its jumps removed and its copies split: started.
      This is a form of the function, and not a probe. *)
  Goal semax_body Vprog [] f_inflate_split inflate_spec.
  Proof.
    Time start_function.
    lazymatch goal with
    | |- semax _ (PROPx _ (LOCALx ?L (SEPx ?S))) _ _ =>
        lazymatch L with context [lvar _here] => idtac end;
        lazymatch L with context [lvar _last] => idtac end;
        lazymatch L with context [lvar _hbuf] => idtac end
    end.
  Abort.
End Inflate.

Module Back.
  Import infback_clight.
  #[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
  Definition Vprog : varspecs. mk_varspecs prog. Defined.

  Definition inflateBack_spec : ident * funspec :=
   DECLARE _inflateBack
    WITH strm : val, inf : val, ind : val, outf : val, outd : val
    PRE [ tptr (Tstruct _z_stream_s noattr),
          tptr (Tfunction ((tptr tvoid) :: (tptr (tptr tuchar)) :: nil) tuint cc_default),
          tptr tvoid,
          tptr (Tfunction ((tptr tvoid) :: (tptr tuchar) :: tuint :: nil) tint cc_default),
          tptr tvoid ]
      PROP () PARAMS (strm; inf; ind; outf; outd) SEP ()
    POST [ tint ]
      EX r : Z, PROP () RETURN (Vint (Int.repr r)) SEP ().

  Goal semax_body Vprog [] f_inflateBack_split inflateBack_spec.
  Proof.
    Time start_function.
  Abort.
End Back.
