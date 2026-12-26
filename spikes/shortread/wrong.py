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
    # A stored block's length is read where the bits stand, without going
    # on to the next whole byte first.
    "no-align": (
        "Items",
        "      let aligned := skipn (length bits mod 8) bits in\n",
        "      let aligned := bits in\n",
        "stored_reads", "Found no subterm matching"),
    # The reader of an item is said to keep its answer when any bits are
    # added, not whole bytes only.
    "any-bits": (
        "Items",
        "    good s -> whole more ->\n"
        "    kept more (item how s bits) (item how s (bits ++ more)).\n",
        "    good s -> True ->\n"
        "    kept more (item how s bits) (item how s (bits ++ more)).\n",
        "item_kept", "Tactic generated a subgoal identical to the original goal"),
    # A byte of a stored block is used, and is not given out as data.
    "data-lost": (
        "Items",
        "          Ok ((data_next last todo', out ++ [Z.of_nat b]), bits1)\n",
        "          Ok ((data_next last todo', out), bits1)\n",
        "data_reads", "Unable to unify"),
    # A copy is made with its length and its distance the wrong way
    # round.
    "copy-swapped": (
        "Items",
        "                  copy out (Z.to_nat distance) (Z.to_nat len)), bits4)\n",
        "                  copy out (Z.to_nat len) (Z.to_nat distance)), bits4)\n",
        "compressed_round", "Unable to unify"),
    # A call that stops for want of bits forgets the bits it holds.
    "forgets": (
        "Resume",
        "         | Short => Some (Wants, s, bits)\n",
        "         | Short => Some (Wants, s, [])\n",
        "go_run", "Unable to find an instance for the variables"),
    # A call that stops for want of bits is taken to have ended.
    "ends-early": (
        "Resume",
        "         | Short => Some (Wants, s, bits)\n",
        "         | Short => Some (Done, s, bits)\n",
        "go_run", "Unable to find an instance for the variables"),
    # The function with room: a call that stops because its room is used
    # up says that the stream has ended.
    "room-says-done": (
        "Room",
        "      then Some (RFull, (p, out1, [], false), bits, room1)\n",
        "      then Some (RDone, (p, out1, [], false), bits, room1)\n",
        "go_room_reads", "No primitive equality found", "RoomEnd"),
    # The function with room: a copy from too far back is passed over,
    # and the function forgets that it was.
    "room-forgets-far": (
        "Room",
        "            | Some bits' => Some (RFull, (p, out1, [], true), bits', room1)\n",
        "            | Some bits' => Some (RFull, (p, out1, [], false), bits', room1)\n",
        "go_room_reads", "Unable to unify", "RoomEnd"),
    # The fast decoder: the byte a distance back is taken one place too
    # far back.
    "fast-back": (
        "Fast",
        "  | S d => nth d rout 0%Z\n",
        "  | S d => nth (S d) rout 0%Z\n",
        "back_rev", "Cannot find witness"),
    # The fast decoder: its reader of a number says "short" when exactly
    # the bits it needs are left.
    "fast-short": (
        "Fast",
        "  if length first <? width then Short\n",
        "  if length first <=? width then Short\n",
        "read_number_f_same", "Unable to unify"),
    # The fast decoder: a byte of a stored block is added to the data and
    # not counted.
    "fast-count": (
        "Fast",
        "          Ok ((data_next last todo', (Z.of_nat b :: rout, (n + 1)%Z)), bits1)\n",
        "          Ok ((data_next last todo', (Z.of_nat b :: rout, n)), bits1)\n",
        "item_f_same", "Found no subterm matching"),
    # The fast function with room: the bytes it writes are not counted.
    "fastroom-count": (
        "FastRoom",
        "  let n1 := (n + Z.of_nat k)%Z in\n",
        "  let n1 := n in\n",
        "go_room_f_same", "Found no subterm matching"),
    # The fast function with room: the bytes an item added are kept the
    # wrong way round.
    "fastroom-added": (
        "FastRoom",
        "                  (rev (firstn (Z.to_nat (n' - n1)) rout')) false bits' room1\n",
        "                  (firstn (Z.to_nat (n' - n1)) rout') false bits' room1\n",
        "go_room_f_same", "Found no subterm matching"),
    # The stream is said to be brought to its end by calls that may be
    # given no room.
    "progress-no-room": (
        "RoomProgress",
        "    Forall (fun room => 0 < room) rooms ->\n",
        "    Forall (fun room => 0 <= room) rooms ->\n",
        "drains", "Cannot find witness"),
    # The stream is said to be ended one call sooner.
    "progress-sooner": (
        "RoomProgress",
        "      n <= length final /\\\n",
        "      n < length final /\\\n",
        "room_comes_to_end", "Cannot find witness"),
    # zlib's timing is said to read the head of a dynamic block that
    # Milestone 2 reads if its code has a code for the byte 255, where
    # what it needs is one for the end of the block.
    "progress-any-code": (
        "RoomProgress",
        "  nth 256 litlen 0 <> 0 ->\n",
        "  nth 255 litlen 0 <> 0 ->\n",
        "read_dynamic_codes_ok_z", "Found no subterm matching"),
    # The caller's loop: after a call that wants input, the caller gives
    # none and drops the piece it should have given.
    "pieces-dropped": (
        "RoomPieces",
        "                match loop rooms' s' held' next later' with\n",
        "                match loop rooms' s' held' [] later' with\n",
        "loop_ends", "Found no subterm matching"),
    # The loop is said to end one call sooner.
    "pieces-sooner": (
        "RoomPieces",
        "      n <= S (length later + (length final - length (written s))) /\\\n",
        "      n <= length later + (length final - length (written s)) /\\\n",
        "loop_ends", "Cannot find witness"),
    # The start of a stream is said never to make a call wait for input,
    # where what is so is that it is never refused.
    "start-never-waits": (
        "RoomPieces",
        "        (held ++ bits_of_bytes (concat (map fst calls)) ++ future) final ->\n"
        "      stop' <> RRefused /\\ passed_far s' = false.\n",
        "        (held ++ bits_of_bytes (concat (map fst calls)) ++ future) final ->\n"
        "      stop' <> RWants /\\ passed_far s' = false.\n",
        "calls_on_way", "No primitive equality found"),
    # zlib's third timing: a code for the code lengths with no code in
    # it is refused one bit sooner than zlib refuses it.
    "empty-one-bit-sooner": (
        "Timing",
        "      if length bits4 <? hlit + hdist + 258 then Short else Bad\n",
        "      if length bits4 <? hlit + hdist + 257 then Short else Bad\n",
        "empty_code_refused_on_time", "Unable to unify"),
    # The function in the decided shape: a call that stops for want of
    # room keeps every bit left, whole bytes among them.  That is the
    # fault of Room.v's shape, which the review of the branch found.
    "keeps-whole-bytes": (
        "Call",
        "              Some (stop, (k', firstn pre rest, false),\n",
        "              Some (stop, (k', rest, false),\n",
        "nothing_lost", "The variable rest was not found"),
    # A call that stops for want of room says it took every byte.
    "says-it-took-all": (
        "Call",
        "                    length given - untaken, room')\n"
        "          end\n",
        "                    length given, room')\n"
        "          end\n",
        "nothing_lost", "while it is expected to have type"),
    # A call that wants input leaves whole bytes with the caller.
    "wants-leaves-bytes": (
        "Call",
        "          | RWants => Some (RWants, (k', rest, false), length given, room')\n",
        "          | RWants => Some (RWants, (k', rest, false),\n"
        "                           length given - untaken, room')\n",
        "wants_takes_all", "Unable to unify"),
    # What a refusing call takes is counted a bit at a time, where zlib
    # reads whole bytes.
    "refused-bit-by-bit": (
        "Call",
        "        if refused_on k (firstn (pre + 8 * m) bits) then m\n",
        "        if refused_on k (firstn (pre + m) bits) then m\n",
        "refusals_take", "Unable to unify"),
    # An item is said to leave a start of the bits, not an end.
    "leaves-a-start": (
        "CallEnd",
        "    good s -> item how s bits = Ok (s', rest) ->\n"
        "    exists used, bits = used ++ rest.\n",
        "    good s -> item how s bits = Ok (s', rest) ->\n"
        "    exists used, bits = rest ++ used.\n",
        "item_end", "Unable to unify"),
    # The zlib stream around it: the four bytes of the check value are
    # read with the least first.
    "check-backwards": (
        "ZCall",
        "    else if (msb_first got' =? update 1 (data_of c))%Z\n",
        "    else if (msb_first (rev got') =? update 1 (data_of c))%Z\n",
        "check_part_place", "Unable to unify"),
    # The check value is compared with the Adler-32 of no data.
    "check-of-nothing": (
        "ZCall",
        "    else if (msb_first got' =? update 1 (data_of c))%Z\n",
        "    else if (msb_first got' =? update 1 [])%Z\n",
        "check_part_place", "Unable to unify"),
    # A zlib stream given whole: the call is said to take every byte it
    # was given, where the bytes after the stream are left.
    "one-call-takes-all": (
        "ZCallOne",
        "    taken <= length given /\\\n"
        "    decode_zlib_as how (firstn taken given ++ more)\n",
        "    taken = length given /\\\n"
        "    decode_zlib_as how (firstn taken given ++ more)\n",
        "whole_stream_in_one_call", "Cannot find witness"),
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
