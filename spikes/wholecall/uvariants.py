"""Make wrong versions of uncompress2 as a program, each as a program for
the trial against zlib's uncompress2.

A wrong version is one change to WholeUncompress.ml, which is what Rocq
wrote out of WholeUncompress.v.  The change is made there, and not in
the Rocq, because the Rocq file would not compile with it: its proofs
would stop, as wrong.py shows of three such changes.  The trial has to
tell each from zlib.

Two of them change nothing in the result, the lengths or the bytes in
any case tried: Z_FINISH at every call in place of Z_NO_FLUSH, and the
state given back before the window.  The trial tells them by what
uncompress2 asks of the allocator and gives back to it: with Z_FINISH a
stream cut short makes one request and not two, and zlib gives the
window back first.

Usage: uvariants.py --built DIRECTORY --out DIRECTORY
       DIRECTORY of --built holds the program as it was compiled, and
       order.txt, the compiled files in the order to link them.
"""
import argparse
import pathlib
import shutil
import subprocess
import sys

VARIANTS = {
    # every call is given the whole source again
    "the-whole-source-again": (
        "S.given = (skipn (length (S.all_used acc)) source);",
        "S.given = source;"),
    # the source's length after is all of it
    "all-the-source-used": (
        "(length (S.all_used es))))", "(length source)))"),
    # the result is the last call's return value as it is
    "the-last-return": (
        "(U.result_of source es (last_ret es))", "(last_ret es)"),
    # the destination after is only what was written
    "only-what-was-written": (
        "(app wrote (skipn (length wrote) dest0))", "wrote"),
    # every call is given Z_FINISH
    "finish-at-every-call": (
        "S.how = S.No_flush;", "S.how = S.Finish;"),
    # inflateEnd gives the state back before the window
    "the-state-given-back-first": (
        "Coq_cons (S.The_window, (Coq_cons (S.The_state, Coq_nil)))",
        "Coq_cons (S.The_state, (Coq_cons (S.The_window, Coq_nil)))"),
}


def run(command, where):
    done = subprocess.run(command, cwd=where, capture_output=True, text=True)
    if done.returncode != 0:
        tail = " / ".join((done.stdout + done.stderr).strip().splitlines()[-3:])
        sys.exit(f"uvariants: ERROR {' '.join(command[:3])} in {where}: {tail}")
    return done.stdout + done.stderr


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--built", type=pathlib.Path, required=True)
    parser.add_argument("--out", type=pathlib.Path, required=True)
    args = parser.parse_args()
    source = (args.built / "WholeUncompress.ml").read_text()
    order = (args.built / "order.txt").read_text().split()
    for name, (before, after) in VARIANTS.items():
        if source.count(before) != 1:
            sys.exit(f"uvariants: ERROR {name}: the text to change is not "
                     "found once")
        where = args.out / "uvariants" / name
        if where.exists():
            shutil.rmtree(where)
        shutil.copytree(args.built, where)
        (where / "WholeUncompress.ml").write_text(source.replace(before, after))
        run(["ocamlfind", "ocamlopt", "-w", "-a", "-c", "WholeUncompress.ml"],
            where)
        out = run(["ocamlfind", "ocamlopt"] + order + ["driveru.ml", "-o",
                                                       "umodel"], where)
        if out.strip():
            sys.exit(f"uvariants: ERROR {name}: driveru.ml draws a warning: "
                     f"{out.strip().splitlines()[-1]}")
    print(f"uvariants: {len(VARIANTS)} wrong versions of the program built")


if __name__ == "__main__":
    sys.exit(main())
