#!/usr/bin/env python3
"""Make wrong versions of this spike's files, and check that each fails.

A wrong version is one change to one file, or two that belong
together.  It is made in a directory of its own under wrong/, beside
copies of the other files as they were built.  The files before the one expected to fail have to compile, and
that one has to fail at the place and with the error named here.  The
place is the last of the lines that the proofs print as they go, each
beginning "REACHED:".  So a version that fails for another reason, such
as a change that does not parse, is not counted as refused.

Usage: wrong.py --flags "ROCQ FLAGS" [--jobs N] [--only NAME] GROUP
       GROUP is `callers` or `piece`.  Run in the spike's directory,
       after its files are built.
"""
import argparse
import concurrent.futures
import pathlib
import shlex
import shutil
import subprocess
import sys

# name: (file changed, text before, text after, files that must compile
# first, file that must fail, the place it must fail after, a part of
# the error it must give)
CALLERS = {
    # The second call is told that only the bytes before the first call
    # have been read.
    "old-history": (
        "Feed",
        "                done ++ first, second);",
        "                done, second);",
        [], "Feed", "the second call",
        "No applicable tactic"),
    # The second call is told that no byte has been counted since the
    # first.
    "old-count": (
        "Feed",
        "                tin + Zlength first, tout, total, wrap,",
        "                tin, tout, total, wrap,",
        [], "Feed", "the second call",
        "No applicable tactic"),
    # The second call is told that its room for output is the first
    # call's, when the stream has been given the second.
    "old-room": (
        "Feed",
        "                outp2, sho2, m2,",
        "                outp, sho, m,",
        [], "Feed", "the second call",
        "No applicable tactic"),
    # The caller's contract ends with the two pieces in the other order.
    "swapped": (
        "Feed",
        "         between shs strm state zalloc zfree wrap total\n"
        "           (done ++ first ++ second);",
        "         between shs strm state zalloc zfree wrap total\n"
        "           (done ++ second ++ first);",
        [], "Feed", "after the second call",
        "No applicable tactic"),
    # The caller of a call a byte keeps a count that does not move, and
    # tells each call so.
    "each-count": (
        "FeedEach",
        ["          field_at shs tstream [StructField _total_in]\n"
         "            (Vlong (Int64.repr (tin + i))) strm;",
         "                  tin + i, tout, total, wrap,"],
        ["          field_at shs tstream [StructField _total_in]\n"
         "            (Vlong (Int64.repr tin)) strm;",
         "                  tin, tout, total, wrap,"],
        [], "FeedEach", "after the call",
        "No applicable tactic"),
}

BOTH = ["Held", "PieceSpec"]
PIECE = {
    # What [between] says is held.
    # The bit buffer is said to be empty between calls.
    "hold": (
        "Held",
        "  else if Z.eqb (Zlength done) 5 then 0 else le_value (tl done).",
        "  else 0.",
        BOTH, "PieceProof",
        "the return in the lengths", "No applicable tactic"),
    # No bits are said to be held between calls.
    "bits": (
        "Held",
        "  else if Z.eqb (Zlength done) 5 then 0 else 8 * (Zlength done - 1).",
        "  else 0.",
        BOTH, "PieceProof",
        "the return in the lengths", "No applicable tactic"),
    # The mode is said to stay STORED when all five bytes are read.
    "mode": (
        "Held",
        "  else if Z.eqb (Zlength done) 5 then 16195 else 16193.",
        "  else 16193.",
        BOTH, "PieceProof",
        "the return in COPY", "No applicable tactic"),
    # The last-block flag is said never to be set.
    "last": (
        "Held",
        "  if Z.eqb (Zlength done) 0 then 0 else Z.land (Znth 0 done) 1.",
        "  0.",
        BOTH, "PieceProof",
        "the return in the lengths", "No applicable tactic"),
    # The stored length is said to be the complement.
    "length": (
        "Held",
        "          (Vint (Int.repr (len_of (tl done)))) state",
        "          (Vint (Int.repr (nlen_of (tl done)))) state",
        BOTH, "PieceProof",
        "the return in COPY", "No applicable tactic"),
    # What the contract asks or answers.
    # The bytes given are not counted as used.
    "count": (
        "PieceSpec",
        "           (Vlong (Int64.repr (tin + Zlength new))) strm;",
        "           (Vlong (Int64.repr tin)) strm;",
        ["PieceSpec"], "PieceProof",
        "the return in the lengths", "No applicable tactic"),
    # The length and its complement need not agree.
    "agree": (
        "Held",
        "  len_of (tl l) + nlen_of (tl l) = 65535 /\\ 0 < len_of (tl l).",
        "  0 <= len_of (tl l) + nlen_of (tl l) /\\ 0 < len_of (tl l).",
        BOTH, "PieceProof",
        "all five bytes are held", "No matching clauses for match"),
    # The length may be 0.
    "zero": (
        "Held",
        "  len_of (tl l) + nlen_of (tl l) = 65535 /\\ 0 < len_of (tl l).",
        "  len_of (tl l) + nlen_of (tl l) = 65535 /\\ 0 <= len_of (tl l).",
        BOTH, "PieceProof",
        "all five bytes are held", "No applicable tactic"),
    # A call may give no byte, once the header has been read.
    "none": (
        "PieceSpec",
        "          0 < Zlength new; Zlength done + Zlength new <= 5;",
        "          0 <= Zlength new; 1 <= Zlength done < 5;\n"
        "          Zlength done + Zlength new <= 5;",
        ["PieceSpec"], "PieceProof",
        "after the check of the state", "No matching clauses for match"),
    # The argument flush may be Z_FINISH.
    "finish": (
        "PieceSpec",
        "flush <> 4; flush <> 6;",
        "flush <> 5; flush <> 6;",
        ["PieceSpec"], "PieceProof",
        "no byte is left", "No such contradiction"),
    # The answer is said to be Z_BUF_ERROR.
    "answer": (
        "PieceSpec",
        "    RETURN (Vint (Int.repr 0))",
        "    RETURN (Vint (Int.repr (-5)))",
        ["PieceSpec"], "PieceProof",
        "the return in the lengths", "No applicable tactic"),
    # The byte asked to be the header of a stored block is the second.
    "header": (
        "PieceSpec",
        "          stored_header (Znth 0 (done ++ new));",
        "          stored_header (Znth 1 (done ++ new));",
        ["PieceSpec"], "PieceProof",
        "the header byte is held", "No such assumption"),
}


def deeper(flags):
    """The flags, for a directory two levels further down."""
    return ["../../" + f if f.startswith("../") else f for f in flags]


def one(name, version, flags):
    changed, before, after, first, fails, place, expect = version
    here = pathlib.Path(".")
    where = here / "wrong" / name
    if where.exists():
        shutil.rmtree(where)
    where.mkdir(parents=True)
    for path in list(here.glob("*.v")) + list(here.glob("*.vo")):
        if path.name != "AxiomAudit.v":
            shutil.copy(path, where / path.name)
    text = (where / (changed + ".v")).read_text()
    if isinstance(before, str):
        before, after = [before], [after]
    for old, new in zip(before, after):
        if text.count(old) != 1:
            return (f"wrong: ERROR {name}: the text to change is not "
                    "found once")
        text = text.replace(old, new)
    (where / (changed + ".v")).write_text(text)
    command = ["rocq", "compile"] + deeper(flags)
    for f in first:
        done = subprocess.run(command + [f + ".v"], cwd=where,
                              capture_output=True, text=True)
        if done.returncode:
            return f"wrong: ERROR {name}: {f}.v did not compile"
    done = subprocess.run(command + [fails + ".v"], cwd=where,
                          capture_output=True, text=True)
    out = done.stdout + done.stderr
    if done.returncode == 0:
        return f"wrong: ERROR {name}: {fails}.v compiled"
    reached = [line[len("REACHED: "):] for line in out.splitlines()
               if line.startswith("REACHED: ")]
    last = reached[-1] if reached else "the start"
    if last != place or expect not in out:
        tail = " / ".join(out.strip().splitlines()[-4:])
        return (f"wrong: ERROR {name}: {fails}.v failed otherwise than "
                f"expected, after `{last}`: {tail}")
    return f"wrong: {name} fails in {fails}.v after `{place}`, as it should"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--flags", default="")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--only", help="one version of the group, by name")
    parser.add_argument("group", choices=["callers", "piece"])
    args = parser.parse_args()
    flags = shlex.split(args.flags)
    versions = CALLERS if args.group == "callers" else PIECE
    if args.only:
        if args.only not in versions:
            print(f"wrong: ERROR no version `{args.only}` in the group")
            return 1
        versions = {args.only: versions[args.only]}
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        lines = list(pool.map(lambda nv: one(nv[0], nv[1], flags),
                              versions.items()))
    for line in lines:
        print(line, flush=True)
    bad = [line for line in lines if "ERROR" in line]
    if not bad:
        print(f"wrong: all {len(lines)} of the group `{args.group}` "
              "fail, as they should")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
