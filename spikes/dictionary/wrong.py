#!/usr/bin/env python3
"""Make wrong versions of this spike's files, and check that each fails.

A wrong version is one change to one file.  It is made in a directory of
its own under wrong/, beside copies of the other files as they were
built.  The changed file has to fail to compile, inside the proof named
here and with the error named here.  So a version that fails for another
reason, such as a change that does not parse, is not counted as refused.

Where the change is to a definition and the proof is in another file,
the version names that file as well.  Then the changed file has to
compile, and the file with the proof has to fail.  Where files between
the two stand on the changed one, the version names them too, in
order, and each of them has to compile.

The script's working is that of spikes/shortread's.  The versions are
this spike's.

Usage: wrong.py --flags "ROCQ FLAGS" [--only NAME]
       Run in the spike's directory, after its files are built.
"""
import argparse
import pathlib
import re
import shlex
import shutil
import subprocess
import sys

# name: (file changed, text before, text after, the proof it must fail
# in, a part of the error it must give), or with a sixth part, the file
# that proof is in, or with a seventh, the files between the two
VERSIONS = {
    # The window is said to be made from the start.
    "a-window-made-at-the-start": (
        "DWhole",
        "     dmade := false; ddead := false; din := 0; dout := 0 |}.\n",
        "     dmade := true; ddead := false; din := 0; dout := 0 |}.\n",
        "dstart_is", "Cannot solve this goal", "DWholeSame"),
    # The dictionary is counted with the data that the check value is of.
    "the-dictionary-in-the-check": (
        "DWhole",
        "Definition ddata (c : dshaped) : list Z := skipn (snd c) (data_f (fst c)).\n",
        "Definition ddata (c : dshaped) : list Z := data_f (fst c).\n",
        "no_data_yet", "Unable to unify", "DRules"),
    # The dictionary is put before the data so far, not after it.
    "the-dictionary-before-the-data": (
        "DWhole",
        "  ((p, (rev_append dict newest_first, (n + Z.of_nat (length dict))%Z),\n",
        "  ((p, (newest_first ++ rev dict, (n + Z.of_nat (length dict))%Z),\n",
        "seed_data", "Cannot solve this goal", "DRules"),
    # A wrong dictionary kills the stream.
    "a-wrong-dictionary-is-final": (
        "DWhole",
        "      else Some (InflateStream.Z_DATA_ERROR, false, s)\n",
        "      else Some (InflateStream.Z_DATA_ERROR, false,\n"
        "                 {| dunder := dunder s; dmade := dmade s; ddead := true;\n"
        "                    din := din s; dout := dout s |})\n",
        "a_wrong_dictionary", "Unable to unify", "DRules"),
    # Taking a dictionary makes the window without asking for it.
    "the-window-not-asked-for": (
        "DWhole",
        "  else if granted then\n    (InflateStream.Z_OK, true,\n",
        "  else if granted then\n    (InflateStream.Z_OK, false,\n",
        "the_right_dictionary", "Unable to unify", "DRules"),
    # A refusal when a dictionary is given does not kill the stream.
    "a-refusal-forgotten": (
        "DWhole",
        "     {| dunder := dunder s; dmade := false; ddead := true;\n        din := din s; dout := dout s |}).\n",
        "     {| dunder := dunder s; dmade := false; ddead := ddead s;\n        din := din s; dout := dout s |}).\n",
        "memory_refused_at_a_dictionary", "Cannot solve this goal", "DRules"),
    # After a dictionary, a call still answers the request.
    "the-request-stays": (
        "DWhole",
        "      DWrapped (ZBody, (seed c h, length h)) None\n",
        "      u\n",
        "goes_on", "Unable to unify", "DRules"),
    # Given twice, only the last is said to be kept.
    "only-the-last-is-kept": (
        "DRules",
        "  match have with Some h => h ++ dict | None => dict end.\n",
        "  match have with Some h => dict | None => dict end.\n",
        "the_right_dictionary", "Cannot solve this goal"),
    # The data of a stream with a dictionary is said to be what the
    # blocks give with nothing before them.
    "blocks-with-nothing-before": (
        "DHistory",
        "      blocks rd (bits_of_bytes bytes) before (before ++ data) rest /\\\n",
        "      blocks rd (bits_of_bytes bytes) [] (before ++ data) rest /\\\n",
        "the_data_with_a_dictionary", "while it is expected to have type", "DData"),
    # The dictionary is said to be among the data written.
    "the-dictionary-among-the-data": (
        "DData",
        "  dcalls (seed shaped_start_f dict, length dict) [] c T ->\n",
        "  dcalls (seed shaped_start_f dict, 0) [] c T ->\n",
        "the_data_with_a_dictionary", "Found no subterm matching"),
    # The check value at the end is said to be of the dictionary and the
    # data.
    "the-check-of-the-dictionary-too": (
        "DStream",
        "    msb_first trailer = adler32 data.\n",
        "    msb_first trailer = adler32 (dict ++ data).\n",
        "the_body_after_a_dictionary", "cannot unify"),
    # The identifier in the header is said to be the Adler-32 of the data.
    "the-identifier-of-the-data": (
        "DStream",
        "    msb_first dictid = adler32 dict /\\\n",
        "    msb_first dictid = adler32 data /\\\n",
        "stream_after_names", "while it is expected to have type"),
    # The request is said to come after five bytes.
    "a-request-after-five-bytes": (
        "DStream",
        "        fdict_set flg = true /\\ length dictid = 4 /\\ msb_first dictid = id\n",
        "        fdict_set flg = true /\\ length dictid = 3 /\\ msb_first dictid = id\n",
        "did_place", "Cannot find witness"),
    # The dictionary is said to be among what the calls wrote.
    "the-dictionary-among-what-was-written": (
        "DAnswers",
        "  W1 = [] /\\ zlib_stream_after dict (U1 ++ U2) W2.\nProof.\n  intros R1 Sd R2 AB.\n",
        "  W1 = [] /\\ zlib_stream_after dict (U1 ++ U2) (dict ++ W2).\nProof.\n  intros R1 Sd R2 AB.\n",
        "a_run_with_its_dictionary", "Cannot solve this goal"),
    # The calls before the dictionary are said to end with Z_OK, not with
    # a request.
    "no-request-before-the-dictionary": (
        "DAnswers",
        "  ran (dstart InflateStream.Zlib_wrapped) s1 U1 W1\n      (Some InflateStream.Z_NEED_DICT) ->\n",
        "  ran (dstart InflateStream.Zlib_wrapped) s1 U1 W1\n      (Some InflateStream.Z_OK) ->\n",
        "a_run_with_its_dictionary", "cannot unify"),
    # A raw stream's dictionary is forgotten: the stream is said to stand
    # for what was written with nothing before it.
    "a-raw-stream-without-its-dictionary": (
        "DAnswers",
        "  all_bytes U ->\n  deflate_after zlib_1_4 dict U W.\nProof.\n  intros Sd R AB.\n",
        "  all_bytes U ->\n  deflate_after zlib_1_4 [] U W.\nProof.\n  intros Sd R AB.\n",
        "a_raw_run_with_its_dictionary", "while it is expected to have type"),
    # More bits than a byte's are said to be left after the stream.
    "the-end-not-found": (
        "DHistory",
        "    exists held'. split; [|exact L].\n",
        "    exists (true :: held'). split; [|exact L].\n",
        "took_after_end", "while it is expected to have type"),
    # A state of the whole call with the window refused is said to be
    # one whose window is made.
    "refused-is-made": (
        "DWholeSame",
        "     dmade := match win s with Made => true | _ => false end;\n",
        "     dmade := match win s with Unasked => false | _ => true end;\n",
        "dwhole_call_same", "Unable to unify"),
    # A live raw stream takes a dictionary where data waits.
    "data-that-waits-is-taken": (
        "DWhole",
        "      else if ddead s || snd c then Some (with_window s granted (DBare c))\n",
        "      else if true then Some (with_window s granted (DBare c))\n",
        "a_live_raw_stream_with_data_waiting", "Unable to unify", "DRules"),
    # A raw stream that has failed takes no dictionary where data waits.
    "a-failed-raw-stream-takes-none": (
        "DWhole",
        "      else if ddead s || snd c then Some (with_window s granted (DBare c))\n",
        "      else if false then Some (with_window s granted (DBare c))\n",
        "a_failed_raw_stream_takes_one", "Found no subterm matching", "DRules"),
    # A call whose request for memory was refused is counted among the
    # calls that had their memory.
    "a-refused-call-had-its-memory": (
        "DAnswers",
        "  InflateStream.asked a = false \\/ InflateStream.granted c = true.\n",
        "  InflateStream.asked a = false \\/ InflateStream.granted c = false.\n",
        "granted_call", "Not a discriminable equality"),
    # No distance is said to be greater than 32,767.
    "a-distance-a-byte-short": (
        "DBytes",
        "  table_value distance_table d dbits distance -> (distance <= 32768)%Z.\n",
        "  table_value distance_table d dbits distance -> (distance <= 32767)%Z.\n",
        "distance_at_most", "Cannot find witness"),
    # Data after any numbers at all is said to be bytes.
    "any-history-gives-bytes": (
        "DBytes",
        "  deflate_after rd before bytes data -> all_bytes before -> all_bytes data.\n",
        "  deflate_after rd before bytes data -> all_bytes data.\n",
        "deflate_after_bytes", "No product even after head-reduction"),
    # The stored block's second length is the length again, not its
    # complement.
    "the-length-not-complemented": (
        "DStored",
        "   Z.of_nat (255 - n mod 256); Z.of_nat (255 - n / 256)] ++ d.\n",
        "   Z.of_nat (n mod 256); Z.of_nat (n / 256)] ++ d.\n",
        "reads_stored", "Unable to unify"),
    # The blocks of three bytes are said to be read with seven bytes
    # used.
    "a-block-read-a-byte-short": (
        "DStored",
        "  after_blocks abc 3 = Some (RWants, seed shaped_start_f abc, 8, 0).\n",
        "  after_blocks abc 3 = Some (RWants, seed shaped_start_f abc, 7, 0).\n",
        "abc_read", "Unable to unify"),
    # The blocks of any numbers at all are said to make a stream.
    "the-blocks-of-any-numbers": (
        "DAsBlocks",
        "  all_bytes d ->\n  deflate_after zlib_1_4 d bytes data ->\n"
        "  zlib_deflate (as_blocks d ++ bytes) (d ++ data).\n",
        "  deflate_after zlib_1_4 d bytes data ->\n"
        "  zlib_deflate (as_blocks d ++ bytes) (d ++ data).\n",
        "after_as_block", "No product even after head-reduction"),
    # A stream is said to come to its end whatever the room.
    "an-end-without-room": (
        "DAsBlocks",
        "    length data <= length (ddata cd) + room ->\n    exists cd' taken room',\n",
        "    exists cd' taken room',\n",
        "comes_to_end", "No product even after head-reduction"),
    # A call that stops for more input is said to show a wrong stream.
    "a-stop-for-input-is-a-refusal": (
        "DAsBlocks",
        "    dcall cd given room = Some (RRefused, cd', taken, room') ->\n    ~ deflate_after",
        "    dcall cd given room = Some (RWants, cd', taken, room') ->\n    ~ deflate_after",
        "refusal_is_sound", "while it is expected to have type"),
    # The function is said always to stop short of the end of a stream.
    "takes-less-than-the-stream": (
        "DAsBlocks",
        "    length (as_blocks d) + length T <= u.\n",
        "    length (as_blocks d) + length T < u.\n",
        "taken_within", "Cannot solve this goal"),
    # What is written is said to be all the data, at any call.
    "what-is-written-is-all-the-data": (
        "DOfRuns",
        "  body_after dict (U ++ more) data ->\n  exists rest, data = W ++ rest.\n",
        "  body_after dict (U ++ more) data ->\n  data = W.\n",
        "zlib_written_is_right", "Not the right number of missing arguments"),
    # A raw stream is said to end with no memory asked for, whether or
    # not the window is made.
    "a-raw-end-with-no-window": (
        "DOfRuns",
        "  raw_after dict s U W -> dmade s = true ->\n",
        "  raw_after dict s U W ->\n",
        "raw_comes_to_end", "No product even after head-reduction"),
    # Two streams are said to be one, with any numbers before them.
    "two-streams-of-any-dictionary": (
        "DOfZlib",
        "  all_bytes dict ->\n  deflate_after zlib_1_4 dict a da -> deflate_after zlib_1_4 dict b db ->\n",
        "  deflate_after zlib_1_4 dict a da -> deflate_after zlib_1_4 dict b db ->\n",
        "two_after", "No product even after head-reduction"),
    # "Buffer error" is said to show a wrong stream.
    "buffer-error-is-a-refusal": (
        "DOfZlib",
        "  InflateStream.ret a = InflateStream.Z_DATA_ERROR ->\n  ~ body_after dict\n",
        "  InflateStream.ret a = InflateStream.Z_BUF_ERROR ->\n  ~ body_after dict\n",
        "zlib_refusal_is_sound", "Unable to apply lemma"),
    # A zlib stream is said to end with no memory asked for, whether or
    # not the window is made.
    "a-zlib-end-with-no-window": (
        "DOfZlib",
        "  after_dict dict s U W -> all_bytes U -> dmade s = true ->\n",
        "  after_dict dict s U W -> all_bytes U ->\n",
        "zlib_comes_to_end", "No product even after head-reduction"),
    # The call that ends the stream is said to use a byte more than it
    # was given.
    "an-end-with-a-byte-over": (
        "DOfZlib",
        "    dwrapped_call w given room = Some (ZDone, w', length given, room') /\\\n",
        "    dwrapped_call w given room = Some (ZDone, w', S (length given), room') /\\\n",
        "wrapped_to_end", "Cannot find witness"),
    # --- the draft of the obligations, and the function ---
    # Each is a change to the draft's text that the function does not
    # meet: the proof that it meets the draft has to stop.
    # At a request, a call of inflate is said to use a byte.
    "a-request-uses-a-byte": (
        "DObligations",
        "      ret a = Z_NEED_DICT /\\ used a = 0 /\\ written a = [] /\\\n",
        "      ret a = Z_NEED_DICT /\\ used a = 1 /\\ written a = [] /\\\n",
        "step_rule", 'Found no subterm matching "InflateStream.total_in a\'"', "DMeets"),
    # A dictionary with another Adler-32 is said to be a stream error.
    "a-wrong-dictionary-is-a-stream-error": (
        "DObligations",
        "        r = Z_DATA_ERROR /\\ asked = false\n",
        "        r = Z_STREAM_ERROR /\\ asked = false\n",
        "asked_gave", "Unable to unify", "DMeets"),
    # A dictionary with another Adler-32 is said to leave the stream dead.
    "a-wrong-dictionary-kills-in-the-text": (
        "DObligations",
        "      else p\n",
        "      else Dead id\n",
        "asked_gave", "ddead s = true", "DMeets"),
    # A call is said to leave some of its room.
    "a-call-leaves-some-room": (
        "DObligations",
        "  length (written a) <= room c /\\\n",
        "  length (written a) < room c /\\\n",
        "data_rule", "length more < InflateStream.room c", "DMeets"),
    # Each dictionary that is taken is said to ask for memory.
    "each-dictionary-asks-for-memory": (
        "DObligations",
        "        asked = (match have with None => true | Some _ => false end) /\\\n",
        "        asked = true /\\\n",
        "asked_gave", "Unable to unify", "DMeets"),
    # A dead stream is said to answer that the data is bad.
    "a-dead-stream-refuses-the-data": (
        "DObligations",
        "      ret a = Z_MEM_ERROR /\\ used a = 0 /\\ written a = [] /\\ asked a = false /\\\n      total_in a = 6 /\\ total_out a = 0 /\\ adler a = id\n",
        "      ret a = Z_DATA_ERROR /\\ used a = 0 /\\ written a = [] /\\ asked a = false /\\\n      total_in a = 6 /\\ total_out a = 0 /\\ adler a = id\n",
        "step_rule", 'Found no subterm matching "InflateStream.total_in a\'"', "DMeets"),
    # A dictionary is said to be taken before any request.
    "taken-before-a-request-in-the-text": (
        "DObligations",
        "  | Open, Gave _ _ r asked => r = Z_STREAM_ERROR /\\ asked = false\n",
        "  | Open, Gave _ _ r asked => r = Z_OK /\\ asked = false\n",
        "step_rule", "Unable to unify", "DMeets"),
    # A whole stream is said to end with a byte too little of room.
    "an-end-with-too-little-room": (
        "DObligations",
        "     body_after h (U0 ++ rest) data ->\n     length data <= length W0 + room c ->\n",
        "     body_after h (U0 ++ rest) data ->\n     length data <= length W0 + room c + 1 ->\n",
        "data_rule", "length data <= length W0 + InflateStream.room c + 1", "DMeets"),
    # A call that returns Z_OK is said to have ended the stream.
    "ok-is-an-end": (
        "DObligations",
        "  (ret a = Z_STREAM_END -> body_after h U W) /\\\n",
        "  (ret a = Z_OK -> body_after h U W) /\\\n",
        "data_rule", "Unable to apply lemma", "DMeets"),
    # After a dictionary, a call is said to ask for memory.
    "memory-asked-for-in-the-data": (
        "DObligations",
        "  asked a = false /\\\n  (ret a = Z_OK \\/ ret a = Z_BUF_ERROR \\/\n",
        "  asked a = true /\\\n  (ret a = Z_OK \\/ ret a = Z_BUF_ERROR \\/\n",
        "data_rule", "InflateStream.asked a = true", "DMeets"),
    # A call past the header is said to write less than its room.
    "a-call-writes-less-than-its-room": (
        "DBounds",
        "               length more <= room.\n",
        "               length more < room.\n",
        "dwrapped_room", "length more < room"),
    # --- the rules that the obligations without a dictionary have ---
    # After the end, a call of inflate is said to use a byte.
    "after-the-end-a-call-uses-a-byte": (
        "DObligations",
        "      ret a = r0 /\\ used a = 0 /\\ written a = [] /\\ asked a = false /\\\n      total_in a = n /\\ total_out a = m /\\ adler a = ad\n",
        "      ret a = r0 /\\ used a = 1 /\\ written a = [] /\\ asked a = false /\\\n      total_in a = n /\\ total_out a = m /\\ adler a = ad\n",
        "step_rule", "Cannot find witness", "DMeets"),
    # After the end, a dictionary is said to be taken.
    "after-the-end-a-dictionary-is-taken": (
        "DObligations",
        "  | Over _ _ _ _, Gave _ _ r asked => r = Z_STREAM_ERROR /\\ asked = false\n",
        "  | Over _ _ _ _, Gave _ _ r asked => r = Z_OK /\\ asked = false\n",
        "step_rule", "Unable to unify", "DMeets"),
    # With Z_FINISH a call is said never to return Z_BUF_ERROR.
    "finish-never-returns-buffer-error": (
        "DObligations",
        "  | Finish => ret a <> Z_OK\n",
        "  | Finish => ret a <> Z_BUF_ERROR\n",
        "data_rule", "while it is expected to have type", "DMeets"),
    # Z_OK is said to come only with input used.
    "ok-only-with-input-used": (
        "DObligations",
        "      (ret a = Z_OK -> 0 < used a \\/ written a <> []) /\\\n",
        "      (ret a = Z_OK -> 0 < used a) /\\\n",
        "data_rule", "while it is expected to have type", "DMeets"),
    # What has been used is said never to be a whole stream.
    "never-a-whole-stream": (
        "DObligations",
        "  (forall n data, n <= length U -> body_after h (firstn n U) data ->\n     n = length U) /\\\n",
        "  (forall n data, n <= length U -> body_after h (firstn n U) data ->\n     n < length U) /\\\n",
        "data_rule", "n < length (U0 ++ firstn (InflateStream.used a) (InflateStream.given c))", "DMeets"),
    # Only three bytes of the check are said to be used.
    "three-bytes-of-the-check": (
        "DObligations",
        "     (after <> [] -> W = data) /\\ length after <= 4) /\\\n",
        "     (after <> [] -> W = data) /\\ length after <= 3) /\\\n",
        "data_rule", "length after <= 3", "DMeets"),
    # Whatever the check, all the data is said to be written at once.
    "all-the-data-whatever-the-check": (
        "DObligations",
        "  (forall more data after, data_after h (U ++ more) data after ->\n     exists rest, data = W ++ rest) /\\\n",
        "  (forall more data after, data_after h (U ++ more) data after ->\n     data = W) /\\\n",
        "data_rule", "data = W0 ++ InflateStream.written a", "DMeets"),
    # A call is said to stop only when it has used all it was given.
    "a-call-stops-only-for-input": (
        "DObligations",
        "     used a = length (given c) \\/ length (written a) = room c) /\\\n",
        "     used a = length (given c)) /\\\n",
        "data_rule", "Not an inductive goal with 2 constructors", "DMeets"),
    # The call that ends a stream is said to use what follows it too.
    "what-follows-the-stream-is-used": (
        "DObligations",
        "     ret a = Z_STREAM_END /\\ used a = length rest /\\ W = data) /\\\n",
        "     ret a = Z_STREAM_END /\\ used a = length (given c) /\\ W = data) /\\\n",
        "data_rule", "InflateStream.used a = length (InflateStream.given c)", "DMeets"),
    # No more than three bytes of the check are said to be used.
    "the-function-stops-short-of-the-check": (
        "DExact",
        "  (after <> [] -> ddata (snd w) = data) /\\ length after <= 4.\n",
        "  (after <> [] -> ddata (snd w) = data) /\\ length after < 4.\n",
        "x_check", "Cannot find witness"),
    # The call that ends a stream is said to take what follows it too.
    "an-end-that-takes-what-follows": (
        "DExact",
        "    = Some (ZDone, w', length rest, room') /\\\n",
        "    = Some (ZDone, w', length (rest ++ extra), room') /\\\n",
        "wrapped_to_end_more", "Cannot find witness"),
    # A stream is said to be refused for its check with three bytes of it.
    "a-check-refused-at-three-bytes": (
        "DExact",
        "     U = Tb ++ got /\\ length got = 4 /\\\n",
        "     U = Tb ++ got /\\ length got = 3 /\\\n",
        "xstep", "length (firstn t (skipn tk given)) = 3"),
    # A call that stops for want of room is said to leave some.
    "a-full-call-leaves-room": (
        "DBounds",
        "               length more = room.\n",
        "               length more < room.\n",
        "dwrapped_full", "Cannot find witness"),
    # --- the draft for a raw stream ---
    # The dictionary at the start is said to ask for no memory.
    "raw-the-first-dictionary-asks-no-memory": (
        "DRawObligations",
        "  | RStart, Gave dict granted r asked =>\n      asked = true /\\ r = (if granted then Z_OK else Z_MEM_ERROR)\n",
        "  | RStart, Gave dict granted r asked =>\n      asked = false /\\ r = (if granted then Z_OK else Z_MEM_ERROR)\n",
        "rstep", "asked = false", "DRawMeets"),
    # After the end, a call of inflate is said to use a byte.
    "raw-after-the-end-a-call-uses-a-byte": (
        "DRawObligations",
        "      ret a = r0 /\\ used a = 0 /\\ written a = [] /\\ asked a = false /\\\n      total_in a = n /\\ total_out a = m\n",
        "      ret a = r0 /\\ used a = 1 /\\ written a = [] /\\ asked a = false /\\\n      total_in a = n /\\ total_out a = m\n",
        "rstep", "Cannot find witness", "DRawMeets"),
    # A stream that was refused its memory is said to go on.
    "raw-a-dead-stream-goes-on": (
        "DRawObligations",
        "      ret a = Z_MEM_ERROR /\\ used a = 0 /\\ written a = [] /\\ asked a = false /\\\n      total_in a = 0 /\\ total_out a = 0\n",
        "      ret a = Z_BUF_ERROR /\\ used a = 0 /\\ written a = [] /\\ asked a = false /\\\n      total_in a = 0 /\\ total_out a = 0\n",
        "rstep", 'Found no subterm matching "InflateStream.total_in a\'"', "DRawMeets"),
    # A dictionary given in the middle is said to leave the promise standing.
    "raw-a-dictionary-in-the-middle-keeps-the-promise": (
        "DRawObligations",
        "  | RGoing _ U W, Gave _ _ _ _ => RFree (length U) (length W) false\n",
        "  | RGoing _ U W, Gave _ _ _ _ => RGoing [] U W\n",
        "rstep", "while it is expected to have type \"all_bytes []\"", "DRawMeets"),
    # After memory was refused at the start, a dictionary is said to
    # bring the stream back.
    "raw-a-dictionary-brings-a-dead-stream-back": (
        "DRawObligations",
        "  | RDead, Gave _ _ _ _ => RFree 0 0 true\n",
        "  | RDead, Gave _ _ _ _ => RFree 0 0 false\n",
        "rstep", "while it is expected to have type \"ddead s1 = false\"", "DRawMeets"),
    # A call of inflate on a free stream is said to ask for memory.
    "raw-a-free-call-asks-for-memory": (
        "DRawObligations",
        "  | RFree n m false, Inflated c a =>\n      asked a = false /\\\n",
        "  | RFree n m false, Inflated c a =>\n      asked a = true /\\\n",
        "free_call", "while it is expected to have type \"InflateStream.asked a = true\"", "DRawMeets"),
    # A call of inflate on a free stream is said to count three bytes
    # that it did not write.
    "raw-a-free-call-counts-the-dictionary": (
        "DRawObligations",
        "      total_in a = n + used a /\\ total_out a = m + length (written a)\n",
        "      total_in a = n + used a /\\ total_out a = m + 3 + length (written a)\n",
        "free_call", "Cannot find witness", "DRawMeets"),
    # A dictionary given to a free stream is said to ask for a window.
    "raw-a-free-dictionary-asks-for-a-window": (
        "DRawObligations",
        "  | RFree _ _ false, Gave _ _ r asked => asked = false /\\ r = Z_OK\n",
        "  | RFree _ _ false, Gave _ _ r asked => asked = true /\\ r = Z_OK\n",
        "rstep", "Unable to unify \"true\" with \"false\"", "DRawMeets"),
    # What has been used is said never to be a whole stream.
    "raw-never-a-whole-stream": (
        "DRawObligations",
        "  (forall n data, n <= length U -> raw_after_dict h (firstn n U) data ->\n     n = length U) /\\\n",
        "  (forall n data, n <= length U -> raw_after_dict h (firstn n U) data ->\n     n < length U) /\\\n",
        "raw_data_rule", "Cannot find witness", "DRawMeets"),
    # With Z_FINISH a call is said never to return Z_BUF_ERROR.
    "raw-finish-never-returns-buffer-error": (
        "DRawObligations",
        "  | Finish => ret a <> Z_OK\n",
        "  | Finish => ret a <> Z_BUF_ERROR\n",
        "raw_data_rule", "InflateStream.Z_BUF_ERROR ->", "DRawMeets"),
    # A call is said to stop only when it has used all it was given.
    "raw-a-call-stops-only-for-input": (
        "DRawObligations",
        "     used a = length (given c) \\/ length (written a) = room c) /\\\n",
        "     used a = length (given c)) /\\\n",
        "raw_data_rule", "Not an inductive goal with 2 constructors", "DRawMeets"),
    # The call that ends a stream is said to use what follows it too.
    "raw-what-follows-the-stream-is-used": (
        "DRawObligations",
        "     ret a = Z_STREAM_END /\\ used a = length rest /\\ W = data) /\\\n",
        "     ret a = Z_STREAM_END /\\ used a = length (given c) /\\ W = data) /\\\n",
        "raw_data_rule", "InflateStream.used a = length (InflateStream.given c)", "DRawMeets"),
    # An end is said to be of the data written twice over.
    "raw-an-end-of-any-bytes": (
        "DRawObligations",
        "  (ret a = Z_STREAM_END -> raw_after_dict h U W) /\\\n",
        "  (ret a = Z_STREAM_END -> raw_after_dict h U (W ++ W)) /\\\n",
        "raw_data_rule", "((W0 ++ InflateStream.written a) ++ W0 ++ InflateStream.written a)", "DRawMeets"),
    # --- the counters ---
    # The six bytes of the header are said not to be counted.
    "the-header-is-not-counted": (
        "DObligations",
        "  total_in a = 6 + length (U0 ++ taken (c, a)) /\\\n",
        "  total_in a = length (U0 ++ taken (c, a)) /\\\n",
        "counters_rule", "din s1 = length (U ++ InflateStream.taken (c, a))", "DMeets"),
    # adler is said to be of what was written before the call.
    "adler-is-of-what-was-written-before": (
        "DObligations",
        "  adler a = adler32 (W0 ++ written a).\n",
        "  adler a = adler32 W0.\n",
        "counters_rule", 'Unable to unify "W" with "W ++ InflateStream.written a"', "DMeets"),
    # After the end, a call is said to count a byte.
    "after-the-end-a-byte-is-counted": (
        "DObligations",
        "      total_in a = n /\\ total_out a = m /\\ adler a = ad\n",
        "      total_in a = S n /\\ total_out a = m /\\ adler a = ad\n",
        "step_rule", "Cannot find witness", "DMeets"),
    # At a request, the header is said not to be counted.
    "a-request-counts-nothing": (
        "DObligations",
        "      asked a = false /\\ adler a = id /\\ total_in a = 6 /\\ total_out a = 0\n",
        "      asked a = false /\\ adler a = id /\\ total_in a = 0 /\\ total_out a = 0\n",
        "step_rule", "din s = 0", "DMeets"),
    # A dead stream is said to have counted nothing.
    "a-dead-stream-counted-nothing": (
        "DObligations",
        "      total_in a = 6 /\\ total_out a = 0 /\\ adler a = id\n",
        "      total_in a = 0 /\\ total_out a = 0 /\\ adler a = id\n",
        "step_rule", "din s = 0", "DMeets"),
    # Of a raw stream, six bytes are said to be counted for a header.
    "raw-a-header-is-counted": (
        "DRawObligations",
        "  total_in a = length (U0 ++ taken (c, a)) /\\\n",
        "  total_in a = 6 + length (U0 ++ taken (c, a)) /\\\n",
        "rstep", "din s1 = 6 + length (U ++ InflateStream.taken (c, a))", "DRawMeets"),
    # Of a raw stream, after the end a call is said to count a byte.
    "raw-after-the-end-a-byte-is-counted": (
        "DRawObligations",
        "      ret a = r0 /\\ used a = 0 /\\ written a = [] /\\ asked a = false /\\\n      total_in a = n /\\ total_out a = m\n",
        "      ret a = r0 /\\ used a = 0 /\\ written a = [] /\\ asked a = false /\\\n      total_in a = S n /\\ total_out a = m\n",
        "rstep", "Cannot find witness", "DRawMeets"),
    # Of a raw stream, a dead one is said to count a byte.
    "raw-a-dead-stream-counts": (
        "DRawObligations",
        "      total_in a = 0 /\\ total_out a = 0\n",
        "      total_in a = 1 /\\ total_out a = 0\n",
        "rstep", "din s = 1", "DRawMeets"),
    # What is always done, added on 2026-12-28 after the independent read.
    # A wrong check is said to be refused whatever the room.
    "a-wrong-check-is-refused-with-no-room": (
        "DObligations",
        "     length after = 4 -> msb_first after <> adler32 data ->\n     length data <= length W0 + room c ->\n",
        "     length after = 4 -> msb_first after <> adler32 data ->\n",
        "data_rule", "No product even after head-reduction", "DMeets"),
    # A check that is cut short is said to end the stream.
    "a-short-check-ends-the-stream": (
        "DObligations",
        "     (ret a = Z_OK \\/ ret a = Z_BUF_ERROR)) /\\\n",
        "     (ret a = Z_STREAM_END)) /\\\n",
        "data_rule", "tauto failed", "DMeets"),
    # Output that waits is said to be written with no room.
    "output-is-written-with-no-room": (
        "DObligations",
        "     W0 <> data -> 0 < room c -> written a <> []) /\\\n",
        "     W0 <> data -> written a <> []) /\\\n",
        "data_rule", "cannot unify \"InflateStream.written a = []\" and \"0 < InflateStream.room c\"", "DMeets"),
    # The same, of a raw stream.
    "raw-output-is-written-with-no-room": (
        "DRawObligations",
        "     W0 <> data -> 0 < room c -> written a <> []) /\\\n",
        "     W0 <> data -> written a <> []) /\\\n",
        "raw_data_rule", "cannot unify \"InflateStream.written a = []\" and \"0 < InflateStream.room c\"", "DRawMeets"),
    # The function for the data is said to write with no room.
    "the-function-writes-with-no-room": (
        "DAsBlocks",
        "    ddata cd <> data -> 0 < room ->\n    dcall cd given room = Some (stop, cd', taken, room') ->\n    ddata cd' <> ddata cd.\n",
        "    ddata cd <> data ->\n    dcall cd given room = Some (stop, cd', taken, room') ->\n    ddata cd' <> ddata cd.\n",
        "writes_on", "while it is expected to have type \"0 < room\""),
    "the-window-of-a-dictionary-is-not-counted": (
        "DLife",
        "  | Gave _ granted _ asked => asked && granted\n",
        "  | Gave _ _ _ _ => false\n",
        "does_made", "one_if (dmade s) + one_if false", "DLifeMeets"),
    "the-window-is-kept": (
        "DLife",
        "         length (filter is_window freed) = windows_granted (ddone l)\n",
        "         length (filter is_window freed) = 0\n",
        "the_function_lives", "length (filter InflateStream.is_window (gives_back s)) = 0", "DLifeMeets"),
    # No window is said ever to be granted.
    "the-life-allows-no-window": (
        "DLife",
        "       windows_granted (ddone l) <= 1 /\\\n",
        "       windows_granted (ddone l) <= 0 /\\\n",
        "the_function_lives", "while it is expected to have type \"length (filter got_window t) <= 0\"", "DLifeMeets"),
    "the-state-is-given-back-twice": (
        "DLife",
        "         length (filter is_state freed) = 1 /\\\n",
        "         length (filter is_state freed) = 2 /\\\n",
        "the_function_lives", "length (filter InflateStream.is_state (gives_back s)) = 2", "DLifeMeets"),
    "the-function-keeps-the-window": (
        "DLifeMeets",
        "  if dmade s then [InflateStream.The_window; InflateStream.The_state]\n",
        "  if dmade s then [InflateStream.The_state]\n",
        "gives_back_counts", "Cannot find witness"),
    "no-window-is-ever-granted": (
        "DLifeMeets",
        "  druns (dstart k) t s -> windows_granted t <= 1.\n",
        "  druns (dstart k) t s -> windows_granted t <= 0.\n",
        "one_window_at_most", "Cannot find witness"),
    "unread-input-settles-whatever-was-used": (
        "DObligations",
        "  (ret a = Z_OK \\/ ret a = Z_BUF_ERROR -> used a < length (given c) ->\n     next_settled_by (body_after h) U W).\n",
        "  (ret a = Z_OK \\/ ret a = Z_BUF_ERROR ->\n     next_settled_by (body_after h) U W).\n",
        "data_rule", "No product even after head-reduction", "DMeets"),
    "raw-unread-input-settles-whatever-was-used": (
        "DRawObligations",
        "  (ret a = Z_OK \\/ ret a = Z_BUF_ERROR -> used a < length (given c) ->\n     next_settled_by (raw_after_dict h) U W).\n",
        "  (ret a = Z_OK \\/ ret a = Z_BUF_ERROR ->\n     next_settled_by (raw_after_dict h) U W).\n",
        "raw_data_rule", "No product even after head-reduction", "DRawMeets"),
    "the-next-byte-is-one-byte-always": (
        "DObligations",
        "  (exists b, forall more data, stream (I ++ more) data ->\n     nth_error data (length O) = Some b) \\/\n  (forall more data, stream (I ++ more) data ->\n     exists b, hd_error more = Some b /\\ nth_error data (length O) = Some b).\n",
        "  (exists b, forall more data, stream (I ++ more) data ->\n     nth_error data (length O) = Some b).\n",
        "settled_raw", "Not an inductive goal with 2 constructors", "DMeets"),
    "a-call-that-wants-input-settles": (
        "DExact",
        "  dwrapped_call w given room = Some (ZFull, w', taken, room') ->\n  CallSettles.settled zlib_checks\n",
        "  dwrapped_call w given room = Some (ZWants, w', taken, room') ->\n  CallSettles.settled zlib_checks\n",
        "wrapped_settles", "cannot unify"),
    "the-function-settles-when-it-wants-input": (
        "DAsBlocks",
        "    dcall cd given room = Some (RFull, cd', taken, room') ->\n    CallSettles.settled zlib_checks\n",
        "    dcall cd given room = Some (RWants, cd', taken, room') ->\n    CallSettles.settled zlib_checks\n",
        "settles_on", "cannot unify \"RWants\" and \"RFull\""),
    # The two rules for data that may not be kept back, proven of the
    # function: DDelivers.v.
    #
    # The dictionary is not put before the data: what the function holds
    # is taken for the data alone.
    "the-dictionary-taken-for-data": (
        "DDelivers",
        "  all_bytes h -> both (as_blocks h ++ B) (h ++ W) full -> dboth h B W full.\n",
        "  all_bytes h -> both (as_blocks h ++ B) W full -> dboth h B W full.\n",
        "both_after", "while it is expected to have type"),
    # A call that fills its room is said to write a byte more than the
    # room.
    "a-full-call-writes-a-byte-more": (
        "DDelivers",
        "     (length (ddata (snd w')) = length (ddata (snd w)) + room)).\n",
        "     (length (ddata (snd w')) = length (ddata (snd w)) + room + 1)).\n",
        "dseen_step", "Cannot find witness"),
    # A stream that was refused is said to keep what has been read.
    "a-refused-stream-keeps-its-place": (
        "DDelivers",
        "  (snd c = false -> seen c T) -> snd c' = false -> seen c' T'.\n",
        "  (snd c = false -> seen c T) -> seen c' T'.\n",
        "slow_calls_seen", "No product even after head-reduction"),
    # A stored block of the dictionary is let be longer than a stored
    # block can be.
    "a-stored-block-too-long": (
        "DDelivers",
        "    all_bytes d -> length d < 256 * 256 -> Nat.divide 8 (length tail) ->\n    P tail (out ++ d) -> P (bits_of_bytes (stored d) ++ tail) out.\n",
        "    all_bytes d -> length d < 256 * 256 * 2 -> Nat.divide 8 (length tail) ->\n    P tail (out ++ d) -> P (bits_of_bytes (stored d) ++ tail) out.\n",
        "front_stored", "while it is expected to have type"),
    # Nine for a caller's loop with a dictionary, of the early hours of
    # 2026-12-29.
    # The loop is said to need no call beyond one for each byte.
    "a-loop-of-one-call-fewer": (
        "DLoop",
        "Theorem loop_calls t :\n  all_common t -> L.follows inp t ->\n  length t <= N + length data + 1.\n",
        "Theorem loop_calls t :\n  all_common t -> L.follows inp t ->\n  length t <= N + length data.\n",
        "loop_calls", "Cannot find witness"),
    # A call that returns Z_OK is let do nothing.
    "a-call-that-does-nothing-returns-ok": (
        "DLoop",
        "      (ret a = Z_OK -> 0 < used a \\/ written a <> []) /\\\n      (ret a = Z_BUF_ERROR -> used a = 0 /\\ written a = [])\n  end /\\\n  (ret a = Z_OK \\/ ret a = Z_BUF_ERROR ->\n     used a = length (given c) \\/ length (written a) = room c) /\\\n  (forall rest extra data, given c = rest ++ extra ->\n     stream (U0 ++ rest) data ->",
        "      (ret a = Z_OK -> True) /\\\n      (ret a = Z_BUF_ERROR -> used a = 0 /\\ written a = [])\n  end /\\\n  (ret a = Z_OK \\/ ret a = Z_BUF_ERROR ->\n     used a = length (given c) \\/ length (written a) = room c) /\\\n  (forall rest extra data, given c = rest ++ extra ->\n     stream (U0 ++ rest) data ->",
        "ok_calls_work", "Expects a disjunctive pattern with 1 branch"),
    # Output that waits need not be written.
    "output-that-waits-is-not-asked-for": (
        "DLoop",
        "  (forall data, stream U0 data -> W0 <> data -> 0 < room c -> written a <> []).\n\n(** Every call of [t]",
        "  (forall data, stream U0 data -> W0 <> data -> 0 < room c -> True).\n\n(** Every call of [t]",
        "loop_ends", "Unable to unify \"True\" with \"False\""),
    # A call may stop with input and room both left.
    "a-call-may-stop-anywhere": (
        "DLoop",
        "  (ret a = Z_OK \\/ ret a = Z_BUF_ERROR ->\n     used a = length (given c) \\/ length (written a) = room c) /\\\n  (forall rest extra data, given c = rest ++ extra ->\n     stream (U0 ++ rest) data ->",
        "  (ret a = Z_OK \\/ ret a = Z_BUF_ERROR -> True) /\\\n  (forall rest extra data, given c = rest ++ extra ->\n     stream (U0 ++ rest) data ->",
        "loop_ends", "Expects a disjunctive pattern with 1 branch"),
    # The request for the dictionary is said to come within five calls.
    "the-request-within-five-calls": (
        "DLoop",
        "  asked (snd e) = false /\\ length (h ++ [e]) <= 6.\n",
        "  asked (snd e) = false /\\ length (h ++ [e]) <= 5.\n",
        "asks_at_the_sixth", "Cannot find witness"),
    # After a dictionary, 1,031 for each byte.
    "one-byte-under-the-bound-after-a-dictionary": (
        "DExpands",
        "  length W <= 1032 * length T.\n",
        "  length W <= 1031 * length T.\n",
        "dcalls_written", "Cannot find witness"),
    # The dictionary's own length is left out of what was there before.
    "the-dictionary-not-counted-as-there-before": (
        "DExpands",
        "Lemma within_with d : within_from (length d) (shaped_with d) 0.\n",
        "Lemma within_with d : within_from 0 (shaped_with d) 0.\n",
        "within_with", "Not convertible"),
    # The caller of a raw stream is allowed one call fewer.
    "a-raw-caller-allowed-one-call-fewer": (
        "DCaller",
        "  raw_after_dict dict (firstn N inp) data ->\n  N + length data + 1 < allowed ->\n",
        "  raw_after_dict dict (firstn N inp) data ->\n  N + length data < allowed ->\n",
        "rcaller_of_stream", "Cannot find witness"),
    # The caller is said to stop allowed 1,032 calls for each byte.
    "a-caller-allowed-1032-for-each-byte": (
        "DCaller",
        "Theorem rcaller_stops cuts inp dict allowed :\n  all_bytes inp -> all_bytes dict ->\n  1033 * length inp < allowed ->\n",
        "Theorem rcaller_stops cuts inp dict allowed :\n  all_bytes inp -> all_bytes dict ->\n  1032 * length inp < allowed ->\n",
        "rcaller_stops", "Cannot find witness"),
    # The caller of a raw stream is refused the window, and goes on.
    "a-raw-caller-refused-the-window": (
        "DCaller",
        "  match set_dictionary rstart dict true with\n  | None => RNo_answer\n",
        "  match set_dictionary rstart dict false with\n  | None => RNo_answer\n",
        "rcaller_never_fails", "Found no subterm matching"),
    # --- rule 27 after a dictionary: a first block of the reserved type ---
    # The call is said to use two bytes.
    "a-reserved-block-uses-two-bytes": (
        "DObligations",
        "    ret a = Z_DATA_ERROR /\\ used a = 1 /\\\n",
        "    ret a = Z_DATA_ERROR /\\ used a = 2 /\\\n",
        "zlib_first_reserved", 'expected to have type "InflateStream.used a = 2"', "DReserved",
        ("DMeets", "DRawObligations", "DRawMeets")),
    # The call is said to return Z_OK.
    "a-reserved-block-is-ok": (
        "DObligations",
        "    ret a = Z_DATA_ERROR /\\ used a = 1 /\\\n",
        "    ret a = Z_OK /\\ used a = 1 /\\\n",
        "zlib_first_reserved", 'Unable to unify "InflateStream.Z_OK"', "DReserved",
        ("DMeets", "DRawObligations", "DRawMeets")),
    # The call is said to ask for memory.
    "a-reserved-block-asks-for-memory": (
        "DObligations",
        "    W0 ++ written a = [] /\\ asked a = false.\n",
        "    W0 ++ written a = [] /\\ asked a = true.\n",
        "zlib_first_reserved", 'expected to have type "InflateStream.asked a = true"', "DReserved",
        ("DMeets", "DRawObligations", "DRawMeets")),
    # It is said of every call in the data, not only of the first byte.
    "a-reserved-block-anywhere-in-the-data": (
        "DObligations",
        "  | Going _ [] W, Inflated c a => first_reserved W c a\n",
        "  | Going _ _ W, Inflated c a => first_reserved W c a\n",
        "step_refuses", 'Attempt to save an incomplete proof', "DReserved",
        ("DMeets", "DRawObligations", "DRawMeets")),
    # It is said at a request, before the dictionary is taken.
    "a-reserved-block-at-the-request": (
        "DObligations",
        "  | Asked _ (Some _), Inflated c a => first_reserved [] c a\n",
        "  | Asked _ _, Inflated c a => first_reserved [] c a\n",
        "step_refuses", 'Unexpected introduction pattern', "DReserved",
        ("DMeets", "DRawObligations", "DRawMeets")),
    # Of a raw stream it is said of every call in the data.
    "a-raw-reserved-block-anywhere-in-the-data": (
        "DRawObligations",
        "  | RGoing _ [] W, Inflated c a => first_reserved W c a\n",
        "  | RGoing _ _ W, Inflated c a => first_reserved W c a\n",
        "rstep_refuses", 'Attempt to save an incomplete proof', "DReserved", ("DRawMeets",)),
    # Of a raw stream it is said where the stream is free.
    "a-reserved-block-where-a-raw-stream-is-free": (
        "DRawObligations",
        "  | RGoing _ [] W, Inflated c a => first_reserved W c a\n",
        "  | RGoing _ [] W, Inflated c a => first_reserved W c a\n"
        "  | RFree _ _ false, Inflated c a => first_reserved [] c a\n",
        "rstep_refuses", 'rrefused_at (RFree n m dead)', "DReserved", ("DRawMeets",)),
    # From its start the function is said to take two bytes in refusing.
    "the-refusal-takes-two-bytes": (
        "DReserved",
        "  = Some (RRefused, (start_with before, [], true), 1, room).\n",
        "  = Some (RRefused, (start_with before, [], true), 2, room).\n",
        "with_refuses", 'Unable to unify "Some (RRefused, (start_with before, [], true), 2, room)"'),
    # Any first byte is said to be taken, a reserved one too.
    "a-reserved-byte-is-taken-and-gone-past": (
        "DReserved",
        "  ~ S.reserved_block b ->\n  slow (shaped_with before) (b :: more) room = Some (stop, c', taken, room') ->\n  1 <= taken.\n",
        "  slow (shaped_with before) (b :: more) room = Some (stop, c', taken, room') ->\n  2 <= taken.\n",
        "with_takes", 'No primitive equality found'),
    # A raw stream's life with every rule, said to be a zlib stream's.
    # Of 2026-12-30.
    "a-raw-life-as-a-zlib-stream's": (
        "DLifeObliged",
        "  druns (dstart InflateStream.Raw) t s -> rlives_obliged (life_of t s).\n",
        "  druns (dstart InflateStream.Raw) t s -> dlives_obliged (life_of t s).\n",
        "the_raw_function_lives_obliged",
        'while it is expected to have type "dlives_obliged (life_of t s)"'),
}

PROOF = re.compile(r"^\s*(?:Lemma|Theorem|Example|Definition|Fixpoint)\s+"
                   r"([\w']+)")
AT = re.compile(r'File "\./(\w+)\.v", line (\d+)')


def deeper(flags):
    """The flags, for a directory two levels further down."""
    out = []
    for f in flags:
        out.append("../../" + f if f.startswith("../") else f)
    return out


def one(name, version, flags):
    changed, before, after, proof, expect = version[:5]
    fails = version[5] if len(version) > 5 else changed
    here = pathlib.Path(".")
    where = here / "wrong" / name
    if where.exists():
        shutil.rmtree(where)
    where.mkdir(parents=True)
    for path in list(here.glob("*.v")) + list(here.glob("*.vo")):
        if path.name not in ("AxiomAudit.v", "ExtractD.v"):
            shutil.copy(path, where / path.name)
    text = (where / (changed + ".v")).read_text()
    if text.count(before) != 1:
        return f"wrong: ERROR {name}: the text to change is not found once"
    text = text.replace(before, after)
    (where / (changed + ".v")).write_text(text)
    if fails != changed:
        between = version[6] if len(version) > 6 else ()
        for step in (changed,) + tuple(between):
            done = subprocess.run(["rocq", "compile"] + deeper(flags)
                                  + [step + ".v"], cwd=where,
                                  capture_output=True, text=True)
            if done.returncode != 0:
                tail = " / ".join((done.stdout + done.stderr).strip()
                                  .splitlines()[-3:])
                return (f"wrong: ERROR {name}: {step}.v itself does not "
                        f"compile: {tail}")
        text = (where / (fails + ".v")).read_text()
    done = subprocess.run(["rocq", "compile"] + deeper(flags)
                          + [fails + ".v"], cwd=where,
                          capture_output=True, text=True)
    out = done.stdout + done.stderr
    if done.returncode == 0:
        return f"wrong: ERROR {name}: {fails}.v compiled"
    at = AT.search(out)
    inside = "nowhere"
    if at and at.group(1) == fails:
        for line in text.splitlines()[:int(at.group(2))]:
            m = PROOF.match(line)
            if m:
                inside = m.group(1)
    if inside != proof or expect not in out:
        tail = " / ".join(out.strip().splitlines()[-3:])
        return (f"wrong: ERROR {name}: {fails}.v failed otherwise than "
                f"expected, in `{inside}`: {tail}")
    return f"wrong: {name} fails in {fails}.v in `{proof}`, as it should"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--flags", default="")
    parser.add_argument("--only", help="one version, by name")
    args = parser.parse_args()
    flags = shlex.split(args.flags)
    versions = VERSIONS
    if args.only:
        if args.only not in versions:
            print(f"wrong: ERROR no version `{args.only}`")
            return 1
        versions = {args.only: versions[args.only]}
    lines = [one(name, version, flags) for name, version in versions.items()]
    for line in lines:
        print(line, flush=True)
    bad = [line for line in lines if "ERROR" in line]
    if not bad:
        print(f"wrong: all {len(lines)} wrong versions fail, as they should")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
