#!/usr/bin/env python3
"""Make wrong versions of this spike's files, and check that each fails.

A wrong version is one change to one file.  It is made in a directory of
its own under wrong/, beside copies of the other files as they were
built.  The changed file has to fail to compile, inside the proof named
here and with the error named here.  So a version that fails for another
reason, such as a change that does not parse, is not counted as refused.

Where the change is to a definition and the proof is in another file,
the version names that file as well.  Then the changed file has to
compile, and the file with the proof has to fail.  Where other files
stand between the two, the version names them too, in order, and each
is compiled again and has to compile: so the file with the proof fails
on the change, and not on a compiled file that is out of date.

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
    # With Z_FINISH a call that goes on is said to return Z_OK when it
    # has done something.  Obligation 9 forbids it.
    "finish-returns-ok": (
        "Whole",
        "      if is_finish how || nothing taken wrote then InflateStream.Z_BUF_ERROR else InflateStream.Z_OK\n",
        "      if nothing taken wrote then InflateStream.Z_BUF_ERROR else InflateStream.Z_OK\n",
        "going_case", "Not a discriminable equality", "WholeMeets"),
    # A call that was refused the window is counted by the counters.
    "refusal-counted": (
        "Whole",
        "InflateStream.asked := true;\n                     InflateStream.total_in := counted_in s;\n",
        "InflateStream.asked := true;\n                     InflateStream.total_in := counted_in s + taken;\n",
        "whole_call_z", "counted_in s + taken = counted_in s", "WholeMeets"),
    # After the window is refused, the calls go on as if it were not.
    "refusal-forgotten": (
        "Whole",
        "                  {| under := u'; win := No_memory;\n",
        "                  {| under := u'; win := Unasked;\n",
        "whole_call_z", "Unasked = No_memory", "WholeMeets"),
    # A call asks for the window though it wrote nothing.
    "asks-with-nothing-written": (
        "Whole",
        "  match wrote with\n  | [] => false\n",
        "  match wrote with\n  | [] => true\n",
        "wants_window_goes_on", "No primitive equality found", "WholeMeets"),
    # The call that ends a zlib stream asks for the window.
    "the-end-asks": (
        "Whole",
        "          | Wrapped _ => false\n",
        "          | Wrapped _ => true\n",
        "wants_window_goes_on", "tauto failed", "WholeMeets"),
    # The window is asked for again by a later call.
    "asks-twice": (
        "Whole",
        "                  {| under := u'; win := if ask then Made else win s;\n",
        "                  {| under := u'; win := win s;\n",
        "whole_call_z", "with \"Unasked\"", "WholeMeets"),
    # At a request for a dictionary, adler is the checksum of the data.
    "dictionary-adler-of-data": (
        "Whole",
        "  | Wrapped (ZAsked id, _) => id\n",
        "  | Wrapped (ZAsked id, c) => update 1 (firstn counted (data_f c))\n",
        "going_case", "Unable to unify \"id\"", "WholeMeets"),
    # A clause is said to be the obligations' that is not: with
    # Z_FINISH, that Z_BUF_ERROR is never returned.
    "a-clause-that-is-not-the-text": (
        "WholeMeets",
        "  | S.Finish => S.ret a <> S.Z_OK\n",
        "  | S.Finish => S.ret a <> S.Z_BUF_ERROR\n",
        "never_done_gives_proven", "tauto failed"),
    # A request for a dictionary is said to come after two bytes.
    "a-request-after-two-bytes": (
        "WholeMeets",
        "     k = S.Zlib_wrapped /\\ length I = 6 /\\ names_dictionary I (S.adler a)) /\\\n  (S.ret a = S.Z_MEM_ERROR ->\n",
        "     k = S.Zlib_wrapped /\\ length I = 2 /\\ names_dictionary I (S.adler a)) /\\\n  (S.ret a = S.Z_MEM_ERROR ->\n",
        "never_done_gives_proven", "tauto failed"),
    # With two bytes in hand, three are said to be taken.  Obligation 23
    # says two.
    "three-bytes-of-a-header": (
        "WholeMeets",
        "     (2 <= length (S.all_used h ++ S.given c) -> 2 <= length I)) /\\\n",
        "     (2 <= length (S.all_used h ++ S.given c) -> 3 <= length I)) /\\\n",
        "always_done_gives_proven", "tauto failed"),
    # A dictionary's identifier is said to be five bytes.
    "an-identifier-of-five-bytes": (
        "WholeHeader",
        "          header_ok cmf flg = true /\\ fdict_set flg = true /\\ length idb = 4\n",
        "          header_ok cmf flg = true /\\ fdict_set flg = true /\\ length idb = 5\n",
        "wrapped_header", "Cannot find witness"),
    # Two bytes that are no header are said to be refused with nothing
    # used.  Obligation 19 says the two are used.
    "no-header-and-nothing-used": (
        "WholeMeets",
        "     S.ret a = S.Z_DATA_ERROR /\\ length I = 2 /\\ O = [] /\\ S.asked a = false) /\\\n",
        "     S.ret a = S.Z_DATA_ERROR /\\ length I = 0 /\\ O = [] /\\ S.asked a = false) /\\\n",
        "always_done_gives_proven", "tauto failed"),
    # A call with room for all the data but one byte is said to finish
    # the data.
    "the-end-with-a-byte-of-room-missing": (
        "WholeEnd",
        "    length data <= length (data_s c) + room ->\n    exists c' taken room',\n",
        "    length data <= length (data_s c) + room + 1 ->\n    exists c' taken room',\n",
        "shaped_to_end", "Cannot find witness"),
    # A call that waits for the rest of the check is said to have used
    # nothing.  Obligation 22 says it uses all it was given.
    "a-check-waited-for-and-nothing-used": (
        "WholeEnd",
        "       = Some (ZWants, (ZCheck rest, c'), length given, room') /\\\n",
        "       = Some (ZWants, (ZCheck rest, c'), 0, room') /\\\n",
        "check_in_hand", "Unable to unify"),
    # A call with no room is said to write something of the data left.
    "draining-with-no-room": (
        "WholeEnd",
        "    data_s c <> data -> 0 < room ->\n",
        "    data_s c <> data -> 0 <= room ->\n",
        "drains", 'The term "Pos" has type'),
    # A wrong check value is said to be refused with the data not all
    # written.  Obligation 21 says all the data is written.
    "a-wrong-check-and-other-data": (
        "WholeMeets",
        "       S.ret a = S.Z_DATA_ERROR /\\ O = data /\\\n",
        "       S.ret a = S.Z_DATA_ERROR /\\ O = [] /\\\n",
        "always_done_gives_proven", "tauto failed"),
    # No more than three bytes are said to follow the data in what was
    # taken.  The check is four.
    "three-bytes-of-the-check": (
        "WholeExact",
        "      length after <= 4 /\\ (after <> [] -> O = data).\n",
        "      length after <= 3 /\\ (after <> [] -> O = data).\n",
        "place_begun", "Cannot find witness"),
    # A number under 300 is said to be a byte.
    "a-byte-of-three-hundred": (
        "WholeBytes",
        "Lemma nat_byte n : n < 256 -> is_byte (Z.of_nat n).\n",
        "Lemma nat_byte n : n < 300 -> is_byte (Z.of_nat n).\n",
        "nat_byte", "Cannot find witness"),
    # A part of the bytes taken that is a whole stream is said to be
    # one byte short of all of them.  Obligation 4 says it is all.
    "a-whole-stream-and-a-byte-more": (
        "WholeMeets",
        "  (forall n data, n <= length I -> S.whole k (firstn n I) data ->\n     n = length I) /\\\n  (k = S.Zlib_wrapped ->\n     (forall more data after, S.data_in",
        "  (forall n data, n <= length I -> S.whole k (firstn n I) data ->\n     n + 1 = length I) /\\\n  (k = S.Zlib_wrapped ->\n     (forall more data after, S.data_in",
        "whole_call_exact", "Cannot find witness"),
    # 1,031 bytes for each byte taken.  A pair of two bits gives 258.
    "one-byte-under-the-bound": (
        "WholeExpands",
        "    length (all_data k) + 129 * length held <= initial + 1032 * n.\n",
        "    length (all_data k) + 129 * length held <= initial + 1031 * n.\n",
        "call_expands_from", "Cannot find witness"),
    # A pair is said to give no more than 257 bytes.
    "a-length-of-257": (
        "WholeExpands",
        "  Forall (fun row => (snd row <= 258)%Z) rows.\n",
        "  Forall (fun row => (snd row <= 257)%Z) rows.\n",
        "zlib_rows_within", "Unable to unify"),
    # A caller that may give nothing while input is left.
    "a-caller-that-gives-nothing": (
        "WholeLoop",
        "  {| S.given := firstn (Datatypes.S (bytes_more ct))\n",
        "  {| S.given := firstn (bytes_more ct)\n",
        "looped_follows", "No primitive equality found"),
    # The loop is said to stop within 1,032 calls for each byte, and one.
    "a-call-fewer-for-each-byte": (
        "WholeLoop",
        "  all_bytes inp -> 1033 * length inp + 1 < allowed ->\n",
        "  all_bytes inp -> 1032 * length inp + 1 < allowed ->\n",
        "caller_stops", "Cannot find witness"),
    # inflateEnd gives the window back whether or not it was made.
    "a-window-given-back-that-was-not-made": (
        "WholeUncompress",
        "   | _ => [S.The_state]\n   end).\n",
        "   | _ => [S.The_window; S.The_state]\n   end).\n",
        "life_lives", "Unable to unify"),
    # inflateEnd gives the state back before the window.  zlib gives the
    # window back first.  `lives` counts the pieces and not their order,
    # so no theorem stops: the kept run does, and the trial against
    # zlib's uncompress2 tells it.
    "the-state-given-back-first": (
        "WholeUncompress",
        "   | Made => [S.The_window; S.The_state]\n",
        "   | Made => [S.The_state; S.The_window]\n",
        "a_stream_cut_short", "Unable to unify"),
    # A raw stream that comes to its end is said to be refused.  The
    # proofs of the zlib stream compile with it, and the raw stream's
    # stops.
    "a-raw-end-refused": (
        "Whole",
        "                | RDone => ZDone\n",
        "                | RDone => ZRefused\n",
        "whole_call_r", "Not an inductive goal with 2 constructors",
        "WholeRaw",
        ("WholeFacts", "WholeWritten", "WholeHeader", "WholeEnd",
         "WholeExact", "WholeBytes", "WholeExpands", "WholeMeets")),
    # The loop gives the whole source at every call.
    "the-whole-source-at-every-call": (
        "WholeUncompress",
        "  {| S.given := skipn (length (S.all_used acc)) source;\n",
        "  {| S.given := source;\n",
        "looped_pattern", "Unable to unify"),
    # The loop allows itself one call fewer.
    "a-call-too-few-for-uncompress": (
        "WholeUncompress",
        "  length source + room0 + 2.\n",
        "  length source + room0 + 1.\n",
        "uncompress2_fn_meets", "Cannot find witness"),
    # A raw Deflate stream is said to keep to 1,031 bytes written for
    # each byte used.
    "one-byte-under-the-bound-raw": (
        "WholeRaw",
        "  length (S.all_written h) <= 1032 * length (S.all_used h).\n",
        "  length (S.all_written h) <= 1031 * length (S.all_used h).\n",
        "ran_raw_expands", "Cannot find witness"),
    # After the end of a raw stream a call is said to take a byte.
    "after-the-end-a-byte-is-taken": (
        "WholeRaw",
        "    slow c given room = Some (RDone, c', 0, room') /\\ data_s c' = data_s c.\n",
        "    slow c given room = Some (RDone, c', 1, room') /\\ data_s c' = data_s c.\n",
        "done_call", "while it is expected to have type"),
    # A state that has refused is said to end the stream at the next
    # call.
    "a-refusal-then-the-end": (
        "WholeRaw",
        "  snd c = true -> slow c given room = Some (RRefused, c, 0, room).\n",
        "  snd c = true -> slow c given room = Some (RDone, c, 0, room).\n",
        "failed_call", "Unable to unify"),
    # The whole call is said to name a refusal of the data "the stream
    # has ended".
    "bad-data-named-the-end": (
        "WholeRaw",
        "  | RRefused => ZRefused\n  end.\n",
        "  | RRefused => ZDone\n  end.\n",
        "whole_call_r", "Not convertible"),
    # The two rules for data that may not be kept back, of
    # ../streamobligations/InflateStream.v.
    #
    # A header that asks for a dictionary is taken for one that asks for
    # none: so the bytes after it would be Deflate.  The rules as first
    # written took them so, and were false of zlib.
    "a-header-that-asks-taken-as-plain": (
        "WholeDelivers",
        "  is_byte cmf -> is_byte flg -> zlib_header cmf flg false ->\n",
        "  is_byte cmf -> is_byte flg -> zlib_header cmf flg true ->\n",
        "header_names_none", "while it is expected to have type"),
    # A call that returns Z_BUF_ERROR is said not to go on.
    "a-buffer-error-does-not-go-on": (
        "WholeDelivers",
        "Lemma memory_goes_not_on a : S.ret a = S.Z_MEM_ERROR -> ~ D.goes_on a.\n",
        "Lemma memory_goes_not_on a : S.ret a = S.Z_BUF_ERROR -> ~ D.goes_on a.\n",
        "memory_goes_not_on", "Not a discriminable equality"),
    # The bytes after a header that asks for a dictionary are taken for
    # Deflate, in the function for a zlib stream.
    "an-identifier-read-as-deflate": (
        "DeliversZlib",
        "      fdict_set flg = false -> both B (data_s (snd w')) (stop = ZFull).\n  Proof.\n    intros Calls.\n",
        "      both B (data_s (snd w')) (stop = ZFull).\n  Proof.\n    intros Calls.\n",
        "slow_delivers", "while it is expected to have type"),
    # A call that wants input is said to have written more than the data
    # read.
    "more-written-than-read": (
        "DeliversData",
        "  length D <= length O.\n",
        "  length D < length O.\n",
        "wants_has_all", "Cannot find witness"),
    # A call that was refused is said to keep what has been read.
    "a-refused-call-keeps-its-place": (
        "DeliversSeen",
        "  stop <> RRefused -> seen c' (T ++ firstn taken given).\n",
        "  seen c' (T ++ firstn taken given).\n",
        "seen_kept", "No product even after head-reduction"),
    # A stored block so far is said to have two bytes or more still to
    # come.
    "a-stored-block-with-one-byte-to-come": (
        "DeliversItems",
        "  exists last todo, 0 < todo /\\\n",
        "  exists last todo, 1 < todo /\\\n",
        "stored_so_far_reads", "Cannot find witness"),
    # Obligation 27, a first block of the reserved type.
    #
    # The call that refuses it is said to take the byte after it too.
    "the-byte-after-a-reserved-one-taken": (
        "Reserved",
        "  = Some (RRefused, (room_start, [], true), 1, room).\nProof.\n  intro R. destruct (first_bits",
        "  = Some (RRefused, (room_start, [], true), 2, room).\nProof.\n  intro R. destruct (first_bits",
        "start_refuses", "Unable to unify"),
    # A block of fixed codes, bits 1 and 0, is taken for the reserved
    # type.
    "a-block-of-fixed-codes-taken-for-reserved": (
        "Reserved",
        "    (S.reserved_block b <-> x1 = true /\\ x2 = true).\n",
        "    (S.reserved_block b <-> x1 = true /\\ x2 = false).\n",
        "first_bits", "while it is expected to have type"),
    # A run of zlib on a raw stream is said to be the function's on a
    # zlib stream.
    "a-raw-run-taken-for-a-zlib-stream's": (
        "WholeObliged",
        "  run (start S.Raw) (map fst CaseRuns.pending_copy) = Some CaseRuns.pending_copy.\n",
        "  run (start S.Zlib_wrapped) (map fst CaseRuns.pending_copy) = Some CaseRuns.pending_copy.\n",
        "pending_copy_is_a_run", "Unable to unify"),
    # A life with every obligation, said of a raw stream whatever the
    # kind the calls were of.  Of 2026-12-30.
    "a-raw-life-for-any-kind": (
        "WholeLife",
        "  S.lives_obliged k (life_of es st) /\\ S.expands_within es.\n",
        "  S.lives_obliged S.Raw (life_of es st) /\\ S.expands_within es.\n",
        "life_lives_obliged", 'while it is expected to have type "S.lives S.Raw'),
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
    between = version[6] if len(version) > 6 else ()
    here = pathlib.Path(".")
    where = here / "wrong" / name
    if where.exists():
        shutil.rmtree(where)
    where.mkdir(parents=True)
    for path in list(here.glob("*.v")) + list(here.glob("*.vo")):
        if path.name not in ("AxiomAudit.v", "Extract.v"):
            shutil.copy(path, where / path.name)
    text = (where / (changed + ".v")).read_text()
    if text.count(before) != 1:
        return f"wrong: ERROR {name}: the text to change is not found once"
    text = text.replace(before, after)
    (where / (changed + ".v")).write_text(text)
    if fails != changed:
        for unit in (changed,) + tuple(between):
            done = subprocess.run(["rocq", "compile"] + deeper(flags)
                                  + [unit + ".v"], cwd=where,
                                  capture_output=True, text=True)
            if done.returncode != 0:
                tail = " / ".join((done.stdout + done.stderr).strip()
                                  .splitlines()[-3:])
                return (f"wrong: ERROR {name}: {unit}.v itself does not "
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
