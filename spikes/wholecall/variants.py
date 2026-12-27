#!/usr/bin/env python3
"""Make wrong versions of the whole call, each as a program for the trial.

A wrong version is one change to Whole.v.  It is compiled in a directory
of its own under OUT/variants/, written out as OCaml and linked with
driver.ml, as the function itself is.  The trial then has to tell each
from zlib: a trial that could not would not be telling the function from
zlib either.

These are not the wrong versions of wrong.py, which have to stop a
proof.  Some of these stop no proof here, because what they change is
not yet in a clause that is proven.

Usage: variants.py --flags "ROCQ FLAGS" --out DIRECTORY
       Run in the spike's directory.
"""
import argparse
import pathlib
import shlex
import shutil
import subprocess
import sys

# name: (text before, text after)
VARIANTS = {
    # With Z_FINISH, a call that goes on at the check value asks for the
    # window.
    "finish-asks": (
        "      | ZWants | ZFull => before_check u' || negb (is_finish how)\n",
        "      | ZWants | ZFull => true\n"),
    # The call that ends a raw stream never asks for the window.
    "raw-end-quiet": (
        "          | Bare _ => negb (is_finish how)\n",
        "          | Bare _ => false\n"),
    # The call that ends a zlib stream asks for the window.
    "end-asks": (
        "          | Wrapped _ => false\n",
        "          | Wrapped _ => true\n"),
    # A call that was refused the window is counted by total_in.
    "refused-counts": (
        "InflateStream.asked := true;\n                     InflateStream.total_in := counted_in s;\n",
        "InflateStream.asked := true;\n                     InflateStream.total_in := counted_in s + taken;\n"),
    # With Z_FINISH, a call that goes on and did something returns Z_OK.
    "finish-ok": (
        "      if is_finish how || nothing taken wrote then InflateStream.Z_BUF_ERROR else InflateStream.Z_OK\n",
        "      if nothing taken wrote then InflateStream.Z_BUF_ERROR else InflateStream.Z_OK\n"),
    # Z_SYNC_FLUSH is treated as Z_FINISH.
    "sync-is-finish": (
        "  match how with InflateStream.Finish => true | _ => false end.\n",
        "  match how with InflateStream.No_flush => false | _ => true end.\n"),
    # After the window is refused, the calls go on.
    "refusal-forgotten": (
        "                  {| under := u'; win := No_memory;\n",
        "                  {| under := u'; win := Unasked;\n"),
    # The window is asked for again by a later call.
    "asks-twice": (
        "                  {| under := u'; win := if ask then Made else win s;\n",
        "                  {| under := u'; win := win s;\n"),
    # A raw stream's adler is one, as a zlib stream's is at the start.
    "raw-adler-one": (
        "  | Bare _ => 0%Z\n",
        "  | Bare _ => 1%Z\n"),
}


def run(command, where):
    done = subprocess.run(command, cwd=where, capture_output=True, text=True)
    if done.returncode != 0:
        tail = " / ".join((done.stdout + done.stderr).strip().splitlines()[-3:])
        sys.exit(f"variants: ERROR {' '.join(command[:3])} in {where}: {tail}")
    return done.stdout + done.stderr


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--flags", default="")
    parser.add_argument("--out", type=pathlib.Path, required=True)
    args = parser.parse_args()
    flags = ["-Q", ".", ""] + shlex.split(args.flags)
    source = pathlib.Path("Whole.v").read_text()
    for name, (before, after) in VARIANTS.items():
        if source.count(before) != 1:
            sys.exit(f"variants: ERROR {name}: the text to change is not "
                     "found once")
        where = args.out / "variants" / name
        if where.exists():
            shutil.rmtree(where)
        where.mkdir(parents=True)
        (where / "Whole.v").write_text(source.replace(before, after))
        shutil.copy("Extract.v", where)
        shutil.copy("driver.ml", where)
        run(["rocq", "compile"] + flags + ["Whole.v"], where)
        run(["rocq", "compile"] + flags + ["Extract.v"], where)
        run(["ocamlfind", "ocamlopt", "-w", "-a", "-c", "wholecall.mli",
             "wholecall.ml"], where)
        out = run(["ocamlfind", "ocamlopt", "wholecall.cmx", "driver.ml",
                   "-o", "model"], where)
        if out.strip():
            sys.exit(f"variants: ERROR {name}: driver.ml draws a warning: "
                     f"{out.strip().splitlines()[-1]}")
    print(f"variants: {len(VARIANTS)} wrong versions of the function built")


if __name__ == "__main__":
    sys.exit(main())
