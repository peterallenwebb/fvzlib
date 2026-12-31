#!/usr/bin/env python3
"""Keep WholeEnded.v the same proof as Whole.v.

Whole.v proves zlib's inflate_table, with its structure copies split,
for two of the three kinds of code.  WholeEnded.v proves the function
with a `break` added at the end of the last case of its `switch`, for
all three.  The two proofs are one text but for the places named here:
the function, the contract's name, the premise that the kind is not
distances, and the lemma that joins the start to the rest.

With --check this fails unless WholeEnded.v is exactly what these
changes make of Whole.v.  With --write it writes WholeEnded.v.  So a
change to one proof that is not made to the other stops the build.

Usage: ended.py --check | --write
       Run in the spike's directory.
"""
import pathlib
import sys

# (text in Whole.v, text in WholeEnded.v), each found exactly once.
CHANGES = [
    ("""(** zlib's [inflate_table], whole: it does what the model's says, for
    the code of the code lengths and for literal and length codes.

    The contract is by what the model of [spikes/tables] answers.  The
    function is zlib's with its structure copies split, proven with no
    other function's contract.  Distance codes are not covered: see
    [WholeEnded.v] and the README. *)
""",
     """(** [inflate_table] with a [break] added at the end of the last case of
    its [switch]: it does what the model's says, for every kind of code.

    This file is [Whole.v] with the changes that [ended.py] names, and
    the build checks that it is.  That the added [break] keeps the
    function's behaviour is not proven: see the README. *)
"""),
    ("Require Import WholeDefs.\n", "Require Import WholeDefs Ended.\n"),
    ("Definition inflate_table_spec :", "Definition inflate_table_ended_spec :"),
    ("          ty <> Table.DISTS;\n", ""),
    ("Lemma body_inflate_table :\n"
     "  semax_body Vprog [] f_inflate_table_split inflate_table_spec.",
     "Lemma body_inflate_table_ended :\n"
     "  semax_body Vprog [] f_inflate_table_ended inflate_table_ended_spec."),
    ("  rename H7 into Hnd; rename H8 into Hroomf.\n",
     "  rename H7 into Hroomf.\n"),
    ("apply (from_sorted E gv", "apply (from_sorted_ended E gv"),
    ("(fun _ => Hsafe) Hkinds Hnd\n", "(fun _ => Hsafe) Hkinds\n"),
]


def main():
    if sys.argv[1:] not in (["--check"], ["--write"]):
        print(__doc__.strip().splitlines()[-2].strip())
        return 2
    text = pathlib.Path("Whole.v").read_text()
    for before, after in CHANGES:
        if text.count(before) != 1:
            print(f"ended: ERROR a text to change is not found once in "
                  f"Whole.v: {before.splitlines()[0]}")
            return 1
        text = text.replace(before, after)
    ended = pathlib.Path("WholeEnded.v")
    if sys.argv[1] == "--write":
        ended.write_text(text)
        print("ended: WholeEnded.v written")
        return 0
    if not ended.exists() or ended.read_text() != text:
        print("ended: ERROR WholeEnded.v is not Whole.v with the "
              f"{len(CHANGES)} changes; run `python3 ended.py --write`")
        return 1
    print(f"ended: WholeEnded.v is Whole.v with {len(CHANGES)} changes")
    return 0


if __name__ == "__main__":
    sys.exit(main())
