(** The model as a program, for the test against pristine zlib.

    programs.py compiles this in a directory of its own, beside Table.v
    and Check.v as they are here, the definitions of Sort.v as they
    are here, and Room.vo as it was built here; or beside one of them
    made wrong. *)
From Corelib Require Extraction.
From Stdlib Require Import ZArith List ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZInt.
Require Import Table Check SortDefs Room.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "tablemodel.ml" inflate_table look verdict_of codes_wrong unwritten
  spec_full spec_single sort_symbols reckon.
