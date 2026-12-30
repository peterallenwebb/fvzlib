#!/usr/bin/env python3
"""Write WholeObliged.v's second part, or check that it is up to date.

../streamobligations/CaseRuns.v holds runs of pristine zlib, written by
cases.c.  For each, WholeObliged.v says that the function given the same
calls gives the same answers, and so that the run meets the obligations
whole.  This writes those lemmas after the line that begins the part.

Usage: obliged.py [--check]
       Run in the spike's directory.
"""
import pathlib
import re
import sys

RUNS = pathlib.Path("../streamobligations/CaseRuns.v")
FILE = pathlib.Path("WholeObliged.v")
PART = "(** ** zlib's kept runs *)\n"


def lemmas():
    out, kind = "", None
    for line in RUNS.read_text().splitlines():
        m = re.match(r"\(\* ([a-z_0-9]+): (raw|zlib) stream", line)
        if m:
            kind = (m.group(1),
                    "S.Raw" if m.group(2) == "raw" else "S.Zlib_wrapped")
        m = re.match(r"Definition ([a-z_0-9]+) : list event :=", line)
        if m:
            if not kind or kind[0] != m.group(1):
                sys.exit(f"obliged: ERROR no kind is said for {m.group(1)}")
            n, k = kind
            out += f"""
Lemma {n}_is_a_run :
  run (start {k}) (map fst CaseRuns.{n}) = Some CaseRuns.{n}.
Proof. vm_compute. reflexivity. Qed.
Theorem {n}_obliged : S.obliged {k} CaseRuns.{n}.
Proof. exact (run_obliged _ _ _ {n}_is_a_run). Qed.
"""
    return out


def main():
    text = FILE.read_text()
    if text.count(PART) != 1:
        sys.exit("obliged: ERROR the part for zlib's kept runs is not found")
    want = text[:text.index(PART) + len(PART)] + lemmas()
    runs = want.count("_is_a_run :")
    if "--check" in sys.argv[1:]:
        if text != want:
            sys.exit("obliged: ERROR WholeObliged.v is not what obliged.py "
                     "writes from CaseRuns.v; run it without --check")
        print(f"obliged: WholeObliged.v says of each of the {runs} kept runs "
              f"of zlib that it is a run of the function")
        return 0
    FILE.write_text(want)
    print(f"obliged: wrote {runs} runs")
    return 0


if __name__ == "__main__":
    sys.exit(main())
