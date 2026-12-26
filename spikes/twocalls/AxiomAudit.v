(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt]. *)

Require Held PieceProof Feed FeedEach.

Print Assumptions Held.le_value_app.
Print Assumptions Held.le_value_bound.
Print Assumptions Held.tl_app_one.
Print Assumptions Held.Zlength_tl.
Print Assumptions Held.bytes_tl.
Print Assumptions Held.le_value_next.
Print Assumptions Held.first_new.
Print Assumptions Held.first_done.
Print Assumptions Held.mode_in_range.
Print Assumptions Held.le_value_four.
Print Assumptions Held.bytes_app.
Print Assumptions Held.byte_at.
Print Assumptions Held.bytes_sublist.
Print Assumptions Held.le_value_small.
Print Assumptions Held.land_8k.
Print Assumptions PieceProof.keep_fact.
Print Assumptions PieceProof.land_7.
Print Assumptions PieceProof.loop_mode_type.
Print Assumptions PieceProof.loop_mode_other.
Print Assumptions PieceProof.nothing_after_header.
Print Assumptions PieceProof.body_inflate_piece.
Print Assumptions Feed.inflate_same.
Print Assumptions Feed.composites_same.
Print Assumptions Feed.body_feed2.
Print Assumptions FeedEach.first_of_prefix.
Print Assumptions FeedEach.one_more.
Print Assumptions FeedEach.body_feed_each.
