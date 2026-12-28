#!/usr/bin/env python3
"""Make wrong versions of the function with a dictionary, each as a
program for the trial.

A wrong version is one change to DWhole.v.  It is compiled in a
directory of its own under OUT/variants/, written out as OCaml and
linked with driverd.ml, as the function itself is.  The trial then has
to tell each from zlib: a trial that could not would not be telling the
function from zlib either.

These are not the wrong versions of wrong.py, which have to stop a
proof.

Usage: dvariants.py --flags "ROCQ FLAGS" --out DIRECTORY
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
    # The check value and adler are of the dictionary and the data.
    "the-dictionary-in-the-check": (
        "Definition ddata (c : dshaped) : list Z := skipn (snd c) (data_f (fst c)).\n",
        "Definition ddata (c : dshaped) : list Z := data_f (fst c).\n"),
    # Given twice, only the last is kept.
    "only-the-last-dictionary": (
        "                          | Some h => h ++ dict\n",
        "                          | Some h => dict\n"),
    # Any dictionary is taken, whatever its Adler-32.
    "any-dictionary-taken": (
        "      else if (update 1 dict =? id)%Z then\n",
        "      else if true then\n"),
    # A wrong dictionary kills the stream.
    "a-wrong-dictionary-is-final": (
        "      else Some (InflateStream.Z_DATA_ERROR, false, s)\n",
        "      else Some (InflateStream.Z_DATA_ERROR, false,\n"
        "                 {| dunder := dunder s; dmade := dmade s; ddead := true;\n"
        "                    din := din s; dout := dout s |})\n"),
    # Taking a dictionary makes the window without asking for it.
    "the-window-not-asked-for": (
        "  else if granted then\n    (InflateStream.Z_OK, true,\n",
        "  else if granted then\n    (InflateStream.Z_OK, false,\n"),
    # The dictionary stands before the data backwards.
    "the-dictionary-backwards": (
        "  ((p, (rev_append dict newest_first, (n + Z.of_nat (length dict))%Z),\n",
        "  ((p, (dict ++ newest_first, (n + Z.of_nat (length dict))%Z),\n"),
    # A refusal when a dictionary is given does not kill the stream.
    "a-refusal-forgotten": (
        "     {| dunder := dunder s; dmade := false; ddead := true;\n        din := din s; dout := dout s |}).\n",
        "     {| dunder := dunder s; dmade := false; ddead := ddead s;\n        din := din s; dout := dout s |}).\n"),
    # A zlib stream takes a dictionary at any time.
    "a-zlib-stream-takes-one-at-any-time": (
        "  | DWrapped _ _ => Some (Z_STREAM_ERROR, false, s)\n",
        "  | DWrapped _ _ => Some (InflateStream.Z_OK, false, s)\n"),
    # A raw stream's dictionary is taken but not kept.
    "a-raw-dictionary-not-kept": (
        "      if can_seed c then Some (with_window s granted (DBare (seed c dict)))\n",
        "      if can_seed c then Some (with_window s granted (DBare c))\n"),
    # After a dictionary, the request is still what a call answers.
    "the-request-stays": (
        "      DWrapped (ZBody, (seed c h, length h)) None\n",
        "      u\n"),
    # A dead zlib stream still takes a dictionary.
    "a-dead-stream-takes-one": (
        "      if ddead s then Some (Z_STREAM_ERROR, false, s)\n",
        "      if false then Some (Z_STREAM_ERROR, false, s)\n"),
    # A raw stream that has failed answers nothing for a dictionary
    # where data waits.  The trial lets the function answer nothing only
    # where zlib's state says data waits in a live stream.
    "a-failed-raw-stream-answers-nothing": (
        "      else if ddead s || snd c then Some (with_window s granted (DBare c))\n",
        "      else if false then Some (with_window s granted (DBare c))\n"),
    # A live raw stream takes a dictionary where data waits, and the
    # data that waits is not looked at again.
    "data-that-waits-is-not-looked-at": (
        "      else if ddead s || snd c then Some (with_window s granted (DBare c))\n",
        "      else if true then Some (with_window s granted (DBare c))\n"),
}


def run(command, where):
    done = subprocess.run(command, cwd=where, capture_output=True, text=True)
    if done.returncode != 0:
        tail = " / ".join((done.stdout + done.stderr).strip().splitlines()[-3:])
        sys.exit(f"dvariants: ERROR {where.name}: {command[0]} "
                 f"{command[1]} failed: {tail}")
    return done.stdout + done.stderr


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--flags", default="")
    parser.add_argument("--out", type=pathlib.Path, required=True)
    args = parser.parse_args()
    flags = ["-Q", ".", ""] + shlex.split(args.flags)
    source = pathlib.Path("DWhole.v").read_text()
    for name, (before, after) in VARIANTS.items():
        if source.count(before) != 1:
            sys.exit(f"dvariants: ERROR {name}: the text to change is not "
                     "found once")
        where = args.out / "variants" / name
        if where.exists():
            shutil.rmtree(where)
        where.mkdir(parents=True)
        (where / "DWhole.v").write_text(source.replace(before, after))
        shutil.copy("ExtractD.v", where)
        shutil.copy("driverd.ml", where)
        run(["rocq", "compile"] + flags + ["DWhole.v"], where)
        run(["rocq", "compile"] + flags + ["ExtractD.v"], where)
        run(["ocamlfind", "ocamlopt", "-w", "-a", "-c", "dwhole.mli",
             "dwhole.ml"], where)
        out = run(["ocamlfind", "ocamlopt", "dwhole.cmx", "driverd.ml",
                   "-o", "dmodel"], where)
        if out.strip():
            sys.exit(f"dvariants: ERROR {name}: driverd.ml draws a warning: "
                     f"{out.strip().splitlines()[-1]}")
    print(f"dvariants: {len(VARIANTS)} wrong versions of the function built")


if __name__ == "__main__":
    sys.exit(main())
