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
    # A window of 16K is said to be the function of Room.v, as 32K is.
    "sixteen-k-is-the-same": (
        "Window",
        "  same_32k (room_call_w how r wr 32768%Z s held piece room)\n",
        "  same_32k (room_call_w how r wr 16384%Z s held piece room)\n",
        "room_call_w_32k", "Unable to unify"),
    # A copy is said to reach only what the call has written, and not
    # into the window.
    "reach-forgets-the-window": (
        "Window",
        "  (Z.of_nat (n1 - n0) + Z.min W (Z.of_nat n0))%Z.\n",
        "  (Z.of_nat (n1 - n0))%Z.\n",
        "go_room_w_32k", "Cannot find witness"),
    # The fast function's window is not cut down to the data there was
    # before the call.
    "fast-window-not-cut-down": (
        "WindowFast",
        "Definition reach_f (W n0 n1 : Z) : Z := (Z.max 0 (n1 - n0) + Z.min W n0)%Z.\n",
        "Definition reach_f (W n0 n1 : Z) : Z := (Z.max 0 (n1 - n0) + W)%Z.\n",
        "reach_f_same", "Cannot find witness"),
    # The fast function looks at a copy whose data waits against the
    # window alone, and forgets that less than a window may be written.
    "fast-waiting-against-the-window": (
        "WindowFast",
        "      if waiting_looked_at wr && (0 <? room) && Z.ltb (Z.min W n) dp\n",
        "      if waiting_looked_at wr && (0 <? room) && Z.ltb W dp\n",
        "room_call_wf_same", "Unable to unify"),
    # Of the fast function in the decided shape: whether a call would
    # refuse is asked without the copy whose data waits.
    "fast-refusal-forgets-waiting": (
        "WindowCall",
        "     | _ :: _ => waiting_looked_at wr && Z.ltb (Z.min W n) dp\n",
        "     | _ :: _ => false\n",
        "refused_wf_same", "Cannot solve this goal"),
    # A header that names the window asked for is refused, as one that
    # names a larger window is.
    "equal-window-refused": (
        "WindowZ",
        "  else if (asked <? named)%Z then None\n",
        "  else if (asked <=? named)%Z then None\n",
        "window_of_15", "Unable to unify"),
    # What waits is said to come before what is written.
    "waiting-before-written": (
        "WindowSound",
        "      data = written (forget s') ++ pending (forget s') ++ tail.\n",
        "      data = pending (forget s') ++ written (forget s') ++ tail.\n",
        "window_written_is_right", "Cannot solve this goal"),
    # With a window of 256 bytes a copy from 257 back, cut by the room,
    # is said to be finished by the next call.
    "a-cut-copy-finished": (
        "WindowRuns",
        "  second 256 long_copy 258 1000 = Some (RRefused, 0, 258).\n",
        "  second 256 long_copy 258 1000 = Some (RDone, 3, 517).\n",
        "cut_in_the_copy_refused", "Unable to unify"),
    # With the second switch off, the run that zlib refuses is said to be
    # refused still.
    "switch-off-still-refuses": (
        "WindowRuns",
        "  end = Some (RDone, 3, 517).\n",
        "  end = Some (RRefused, 0, 258).\n",
        "a_copy_begun_is_finished_with_the_switch_off", "Unable to unify"),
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
