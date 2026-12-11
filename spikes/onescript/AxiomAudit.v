(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt]. *)

Require made_ZPlain made_ZTicked made_CPlain made_CTicked made_CGuarded
  made_CBoth made_EPlain made_ETicked made_SPlain made_STicked SyncCheck.

Print Assumptions made_ZPlain.body_adler32_z_buffer.
Print Assumptions made_ZTicked.body_adler32_z_buffer.
Print Assumptions made_CPlain.body_combine_internal.
Print Assumptions made_CTicked.body_combine_internal.
Print Assumptions made_CGuarded.body_combine_internal.
Print Assumptions made_CBoth.body_combine_internal.
Print Assumptions made_EPlain.body_adler32_combine.
Print Assumptions made_ETicked.body_adler32_combine.
Print Assumptions made_SPlain.body_syncsearch.
Print Assumptions made_STicked.body_syncsearch.
Print Assumptions SyncCheck.syncsearch_two_forms.
Print Assumptions SyncCheck.syncsearch_ticked_gives_generated.
Print Assumptions SyncCheck.syncsearch_generated_gives_ticked.
