#!/usr/bin/env python3
"""Build the model as a program for the test, and wrong versions of it.

Each program is made in a directory of its own under OUT/programs/: the
texts of Table.v and Check.v, the definitions of Sort.v (the file up to
the comment that begins its statements, without the files of proofs it
names), and Room.vo as it was built here.  They are compiled there,
written out as OCaml by Extract.v, and linked with driver.ml.

`right` is those texts as they are.  Each of the others is one change to
Table.v or to the definitions of Sort.v.  The test has to tell each from
zlib: a test that could not would not be telling the model from zlib
either.

The changes to Table.v are the wrong versions of the model in wrong.py,
which have to stop a proof as well, with the same texts.

Usage: programs.py --flags "ROCQ FLAGS" --out DIRECTORY
       programs.py --names
       Run in the spike's directory, after its files are built.  With
       --names it prints the names of the wrong programs and stops.
"""
import argparse
import concurrent.futures
import pathlib
import shlex
import shutil
import subprocess
import sys

import wrong

# The comment in Sort.v that begins its statements.
CUT = "(** What zlib's C needs of the second loop"
# The files Sort.v names, and what its definitions need of them.
NAMES = "Require Import Table Lemmas Accepts Single InOrder.\n"
NEEDS = "Require Import Table.\n"

# Wrong versions of the sorting: name: (text before, text after).  The
# first three are in wrong.py as well.
SORTS = {
    "sort-the-offset-not-moved-on": None,
    "sort-the-offsets-begin-at-one": None,
    "sort-the-offset-of-the-length-before": None,
    "sort-symbols-of-one-bit-not-placed": (
        "      if l =? 0 then place (S sym) rest' offs work\n      else place",
        "      if l <=? 1 then place (S sym) rest' offs work\n      else place"),
}


def versions():
    """name: (file, text before, text after), for every wrong program."""
    out = {}
    for name, version in wrong.VERSIONS.items():
        if name.startswith("model-"):
            out[name[len("model-"):]] = ("Table", version[1], version[2])
    for name, change in SORTS.items():
        if change is None:
            version = wrong.VERSIONS[name]
            change = (version[1], version[2])
        out[name] = ("SortDefs", change[0], change[1])
    return out


def run(command, where):
    done = subprocess.run(command, cwd=where, capture_output=True, text=True)
    if done.returncode != 0:
        tail = " / ".join((done.stdout + done.stderr).strip().splitlines()[-3:])
        raise RuntimeError(f"{' '.join(command[:3])} in {where}: {tail}")
    return done.stdout + done.stderr


def build(name, change, texts, flags, out):
    where = out / "programs" / name
    if where.exists():
        shutil.rmtree(where)
    where.mkdir(parents=True)
    texts = dict(texts)
    if change:
        unit, before, after = change
        if texts[unit].count(before) != 1:
            raise RuntimeError(f"{name}: the text to change is not found once")
        texts[unit] = texts[unit].replace(before, after)
    for unit, text in texts.items():
        (where / (unit + ".v")).write_text(text)
    for path in ("Extract.v", "driver.ml", "Room.vo"):
        shutil.copy(path, where)
    for unit in ("Table", "Check", "SortDefs", "Extract"):
        run(["rocq", "compile"] + flags + [unit + ".v"], where)
    run(["ocamlfind", "ocamlopt", "-w", "-a", "-c", "tablemodel.mli",
         "tablemodel.ml"], where)
    said = run(["ocamlfind", "ocamlopt", "tablemodel.cmx", "driver.ml",
                "-o", "model"], where)
    if said.strip():
        raise RuntimeError(f"{name}: driver.ml draws a warning: "
                           f"{said.strip().splitlines()[-1]}")
    return name


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--flags", default="")
    parser.add_argument("--out", type=pathlib.Path)
    parser.add_argument("--names", action="store_true",
                        help="print the names of the wrong programs, and stop")
    args = parser.parse_args()
    wrongs = versions()
    if args.names:
        print(" ".join(wrongs))
        return 0
    if args.out is None:
        parser.error("--out is required")
    flags = ["-Q", ".", ""] + shlex.split(args.flags)
    sort = pathlib.Path("Sort.v").read_text()
    if sort.count(CUT) != 1 or sort.count(NAMES) != 1:
        sys.exit("programs: ERROR Sort.v is not cut as expected")
    texts = {"Table": pathlib.Path("Table.v").read_text(),
             "Check": pathlib.Path("Check.v").read_text(),
             "SortDefs": sort[:sort.index(CUT)].replace(NAMES, NEEDS)}
    jobs = [("right", None)] + list(wrongs.items())
    try:
        with concurrent.futures.ThreadPoolExecutor(6) as pool:
            list(pool.map(lambda job: build(job[0], job[1], texts, flags,
                                            args.out), jobs))
    except RuntimeError as error:
        sys.exit(f"programs: ERROR {error}")
    tables = sum(1 for v in wrongs.values() if v[0] == "Table")
    print(f"programs: the model built, and {tables} wrong versions of it "
          f"and {len(wrongs) - tables} of its sorting")
    return 0


if __name__ == "__main__":
    sys.exit(main())
