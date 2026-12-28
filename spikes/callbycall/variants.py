#!/usr/bin/env python3
"""Make wrong versions of the whole call with any window, each as a
program for the test.

A wrong version is one change to AnyWindow.v.  It is compiled in a
directory of its own under OUT/variants/, written out as OCaml and
linked with driver.ml, as the function itself is.  The test then has to
tell each from zlib: a test that could not would not be telling the
function from zlib either.

Usage: variants.py --flags "ROCQ FLAGS" --out DIRECTORY [--list]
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
        "      | ZWants | ZFull => before_check_w u' || negb (is_finish how)\n",
        "      | ZWants | ZFull => true\n"),
    # The call that ends a raw stream never asks for the window.
    "raw-end-quiet": (
        "          | BareW _ => negb (is_finish how)\n",
        "          | BareW _ => false\n"),
    # The call that ends a zlib stream asks for the window.
    "end-asks": (
        "          | WrappedW _ => false\n",
        "          | WrappedW _ => true\n"),
    # A call that was refused the window is counted by total_in.
    "refused-counts": (
        "InflateStream.asked := true;\n"
        "                     InflateStream.total_in := counted_in_w s;\n",
        "InflateStream.asked := true;\n"
        "                     InflateStream.total_in := counted_in_w s + taken;\n"),
    # After the window is refused, the calls go on.
    "refusal-forgotten": (
        "                  {| under_w := u'; bits := bits s; win_w := No_memory;\n",
        "                  {| under_w := u'; bits := bits s; win_w := Unasked;\n"),
    # The window is asked for again by a later call.
    "asks-twice": (
        "                     win_w := if ask then Made else win_w s;\n",
        "                     win_w := win_w s;\n"),
    # A raw stream's adler is one, as a zlib stream's is at the start.
    "raw-adler-one": (
        "  | BareW _ => 0%Z\n",
        "  | BareW _ => 1%Z\n"),
    # Data that waits for room is not looked at against the window.
    "waiting-off": (
        "  call_wf zlib_checks as_zlib as_zlib_w W true.\n",
        "  call_wf zlib_checks as_zlib\n"
        "    {| next_call_looks := true; waiting_looked_at := false |} W true.\n"),
    # Nor is a copy that was read with no room looked at by the next
    # call.
    "both-off": (
        "  call_wf zlib_checks as_zlib as_zlib_w W true.\n",
        "  call_wf zlib_checks as_zlib\n"
        "    {| next_call_looks := false; waiting_looked_at := false |} W true.\n"),
    # A raw stream's window is twice what was asked for.
    "raw-window-doubled": (
        "      match data_call (2 ^ asked)%Z c given room with\n",
        "      match data_call (2 ^ (asked + 1))%Z c given room with\n"),
    # A zlib stream is read as if 15 had been asked for: no header is
    # refused for its window, and the window is 32K.
    "asked-for-ignored": (
        "      match wrapped_call_w data_call data_wf asked w given room with\n",
        "      match wrapped_call_w data_call data_wf 15 w given room with\n"),
    # A zlib stream's window is asked of the allocator as 32K, whatever
    # its size.
    "asks-for-32k": (
        "  | WrappedW (_, (W, _)) => W\n",
        "  | WrappedW (_, (W, _)) => 32768%Z\n"),
    # inflateEnd is said not to give the window back.
    "window-kept": (
        "  match win_w s with Made => true | _ => false end.\n",
        "  false.\n"),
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
    parser.add_argument("--out", type=pathlib.Path)
    parser.add_argument("--list", action="store_true")
    args = parser.parse_args()
    if args.list:
        print(" ".join(VARIANTS))
        return 0
    flags = ["-Q", ".", ""] + shlex.split(args.flags)
    source = pathlib.Path("AnyWindow.v").read_text()
    for name, (before, after) in VARIANTS.items():
        if source.count(before) != 1:
            sys.exit(f"variants: ERROR {name}: the text to change is not "
                     "found once")
        where = args.out / "variants" / name
        if where.exists():
            shutil.rmtree(where)
        where.mkdir(parents=True)
        (where / "AnyWindow.v").write_text(source.replace(before, after))
        shutil.copy("Extract.v", where)
        shutil.copy("driver.ml", where)
        run(["rocq", "compile"] + flags + ["AnyWindow.v"], where)
        run(["rocq", "compile"] + flags + ["Extract.v"], where)
        run(["ocamlfind", "ocamlopt", "-w", "-a", "-c", "anywindow.mli",
             "anywindow.ml"], where)
        out = run(["ocamlfind", "ocamlopt", "anywindow.cmx", "driver.ml",
                   "-o", "model"], where)
        if out.strip():
            sys.exit(f"variants: ERROR {name}: driver.ml draws a warning: "
                     f"{out.strip().splitlines()[-1]}")
    print(f"variants: {len(VARIANTS)} wrong versions of the function built")
    return 0


if __name__ == "__main__":
    sys.exit(main())
