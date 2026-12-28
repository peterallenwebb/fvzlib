#!/usr/bin/env python3
"""Make wrong versions of this spike's files, and check that each fails.

A wrong version is one change to one file.  It is made in a directory of
its own under wrong/, beside copies of the other files as they were
built.  The changed file has to fail to compile, inside the proof named
here and with the error named here.  So a version that fails for another
reason, such as a change that does not parse, is not counted as refused.

Where the change is to a definition and the proof is in another file,
the version names that file as well.  Then the changed file has to
compile, and the file with the proof has to fail.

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
# that proof is in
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
        done = subprocess.run(["rocq", "compile"] + deeper(flags)
                              + [changed + ".v"], cwd=where,
                              capture_output=True, text=True)
        if done.returncode != 0:
            tail = " / ".join((done.stdout + done.stderr).strip()
                              .splitlines()[-3:])
            return (f"wrong: ERROR {name}: {changed}.v itself does not "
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
