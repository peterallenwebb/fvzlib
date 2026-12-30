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

The script is that of spikes/shortread, with this spike's versions.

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
    # The call that ends a raw stream is said never to ask for the
    # window.
    "raw-end-quiet": (
        "AnyWindow",
        "          | BareW _ => negb (is_finish how)\n",
        "          | BareW _ => false\n",
        "wants_window_tied", "Unable to unify", "AnyWindow15"),
    # A zlib stream starts with a window of 16K, where the function of
    # Whole.v has 32K.
    "starts-at-16k": (
        "AnyWindow",
        "                    WrappedW (ZHead [], (32768%Z, shaped_start_wf))\n",
        "                    WrappedW (ZHead [], (16384%Z, shaped_start_wf))\n",
        "start_tied", "while it is expected to have type", "AnyWindow15"),
    # A raw stream's adler is one.
    "raw-adler-one": (
        "AnyWindow",
        "  | BareW _ => 0%Z\n",
        "  | BareW _ => 1%Z\n",
        "adler_tied", "Unable to unify", "AnyWindow15"),
    # A call that was refused the window is counted by total_in.
    "refused-counts": (
        "AnyWindow",
        "InflateStream.asked := true;\n"
        "                     InflateStream.total_in := counted_in_w s;\n",
        "InflateStream.asked := true;\n"
        "                     InflateStream.total_in := counted_in_w s + taken;\n",
        "any_call_15", "Unable to unify", "AnyWindow15"),
    # The window is asked for again by a later call.
    "asks-twice": (
        "AnyWindow",
        "                     win_w := if ask then Made else win_w s;\n",
        "                     win_w := win_w s;\n",
        "any_call_15", "No such assumption", "AnyWindow15"),
    # A raw stream's window is twice what was asked for.
    "raw-window-doubled": (
        "AnyWindow",
        "      match data_call (2 ^ asked)%Z c given room with\n",
        "      match data_call (2 ^ (asked + 1))%Z c given room with\n",
        "step_tied", "while it is expected to have type", "AnyWindow15"),
    # Asked for 14, the function is said to be the function of Whole.v,
    # as it is asked for 15.
    "fourteen-is-the-same": (
        "AnyWindow15",
        "Lemma start_tied k : whole_tied (start k) (start_any k 15).\n",
        "Lemma start_tied k : whole_tied (start k) (start_any k 14).\n",
        "start_tied", "while it is expected to have type"),
    # A header that names 256 bytes, asked for 256 bytes, is said to be
    # refused.
    "equal-window-refused": (
        "AnyWindowRuns",
        "  = ([(InflateStream.Z_OK, 9, 2, true);\n"
        "      (InflateStream.Z_STREAM_END, 1, 0, false)], 256%Z).\n",
        "  = ([(InflateStream.Z_DATA_ERROR, 2, 0, false);\n"
        "      (InflateStream.Z_DATA_ERROR, 0, 0, false)], 256%Z).\n",
        "header_own_window", "Unable to unify"),
    # The stream of finding F1, paused where zlib refuses it, is said to
    # come to its end.
    "f1-pause-ends": (
        "AnyWindowRuns",
        "  = [(InflateStream.Z_OK, 9, 257, true);\n"
        "     (InflateStream.Z_DATA_ERROR, 0, 0, false)].\n",
        "  = [(InflateStream.Z_OK, 9, 257, true);\n"
        "     (InflateStream.Z_STREAM_END, 5, 3, false)].\n",
        "f1_paused_at_257_refused", "Unable to unify"),
    # The window is said to be 16,384 bytes at most, where a setting of
    # 15 makes one of 32,768.  Of 2026-12-30.
    "the-window-half-as-large-at-most": (
        "Taken",
        "  a_window (window_bytes s) /\\ (256 <= window_bytes s <= 32768)%Z.\n",
        "  a_window (window_bytes s) /\\ (256 <= window_bytes s <= 16384)%Z.\n",
        "the_window_is_one_zlib_makes",
        'while it is expected to have type "(256 <= window_bytes s <= 16384)%Z"'),
    # A zlib stream is said to take a setting of 7.  Of 2026-12-30.
    "a-setting-of-seven-taken": (
        "Taken",
        "  | S.Zlib_wrapped => (asked = 0 \\/ 8 <= asked <= 15)%Z\n  end.\n\nDefinition taken_b",
        "  | S.Zlib_wrapped => (asked = 0 \\/ 7 <= asked <= 15)%Z\n  end.\n\nDefinition taken_b",
        "taken_decided", "tauto failed"),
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
        if path.name not in ("AxiomAudit.v", "Extract.v"):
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
