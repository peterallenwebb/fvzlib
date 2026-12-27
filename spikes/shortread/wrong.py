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
    # A reader that says "short" is said to need two bits more, where
    # one may be enough.
    "short-needs-two": (
        "Needs",
        "  r = Short -> forall x rest, r' = Ok (x, rest) -> "
        "length rest < length more.\n",
        "  r = Short -> forall x rest, r' = Ok (x, rest) -> "
        "S (length rest) < length more.\n",
        "read_number_needs", "Cannot find witness"),
    # A reader is said to need more bits whatever bits come after, not
    # whole bytes only: a stored block finds its byte boundary from the
    # number of bits left.
    "needs-any-bits": (
        "Needs",
        "    good s -> whole more ->\n"
        "    needs more (item how s bits) (item how s (bits ++ more)).\n",
        "    good s -> True ->\n"
        "    needs more (item how s bits) (item how s (bits ++ more)).\n",
        "item_needs", "Tactic generated a subgoal identical to the original goal"),
    # A call that does not refuse is said to have taken every byte it
    # was given, where it leaves with the caller those it did not use.
    "took-every-byte": (
        "CallTook",
        "    stop <> RRefused -> took c' (T ++ firstn taken given).\n",
        "    stop <> RRefused -> took c' (T ++ given).\n",
        "took_kept", "The term"),
    # Fewer than seven bits are said to be kept between calls, where
    # there may be seven.
    "keeps-six-bits": (
        "CallTook",
        "    length held < 8 \\/\n"
        "    (pending k = [] /\\ item_z how (place_of k, written k) held = Short).\n",
        "    length held < 7 \\/\n"
        "    (pending k = [] /\\ item_z how (place_of k, written k) held = Short).\n",
        "took_kept", "Unable to unify"),
    # A refusing call is said to start no stream with the bytes before
    # the refused item only, where the item may not be whole in them.
    "refusal-takes-too-few": (
        "CallRefuse",
        "    call_slow how r true c given room = Some (RRefused, c', taken, room') ->\n"
        "    doomed (T ++ firstn taken given).\n",
        "    call_slow how r false c given room = Some (RRefused, c', taken, room') ->\n"
        "    doomed (T ++ firstn taken given).\n",
        "took2_refused", "cannot unify"),
    # The bytes taken are said to start no stream when the calls say the
    # stream has ended.
    "an-end-starts-no-stream": (
        "CallRefuse",
        "    calls_take call data_of (ZHead [], c0) [] (ZBad, c') T ->\n"
        "    no_stream T.\n",
        "    calls_take call data_of (ZHead [], c0) [] (ZEnd, c') T ->\n"
        "    no_stream T.\n",
        "refusal_is_no_stream", "cannot unify"),
    # A copy from too far back is said to be refused without the bytes
    # after it, whether or not it is whole without them.
    "copy-cut-anywhere": (
        "CallRefuse",
        "  far_back how s (bits ++ more) = Some b4 -> length more <= length b4 ->\n",
        "  far_back how s (bits ++ more) = Some b4 -> True ->\n",
        "far_without", "Cannot find witness"),
    # The identifier asked for is said to be the four bytes read
    # backwards.
    "identifier-backwards": (
        "CallRefuse",
        "          length got = 4 /\\ id = msb_first got\n",
        "          length got = 4 /\\ id = msb_first (rev got)\n",
        "id_part_id", "Attempt to save an incomplete proof"),
    # The loop is said to end a stream within as many calls as the data
    # has bytes, where a stream of no data takes one call.
    "one-call-fewer": (
        "CallEnds",
        "      n <= S (length data) /\\ data_s c' = data.\n",
        "      n <= length data /\\ data_s c' = data.\n",
        "whole_stream_comes_to_end", "Cannot find witness"),
    # A call of the loop may be given no room.
    "a-call-with-no-room": (
        "CallEnds",
        "    decode_zlib_as how bytes = Zlib_decoded data used ->\n"
        "    Forall (fun room => 0 < room) rooms ->\n",
        "    decode_zlib_as how bytes = Zlib_decoded data used ->\n"
        "    Forall (fun room => 0 <= room) rooms ->\n",
        "whole_stream_comes_to_end", "while it is expected to have type"),
    # The loop is said to leave the caller one byte fewer than the bytes
    # after the stream.
    "a-byte-after-is-taken": (
        "CallEnds",
        "      = Some (n, (ZEnd, c'), skipn used bytes) /\\\n",
        "      = Some (n, (ZEnd, c'), skipn (S used) bytes) /\\\n",
        "whole_stream_comes_to_end", "Unable to unify"),
    # A call of the loop that gives in parts may be given no byte.
    "a-call-given-no-byte": (
        "CallGives",
        "      inv w U -> 0 < g -> 0 < room ->\n",
        "      inv w U -> 0 <= g -> 0 < room ->\n",
        "step", "Cannot find witness"),
    # The loop that gives in parts is said to end a stream in one call
    # fewer than the design's bound.
    "one-call-under-the-bound": (
        "CallGives",
        "        n <= S (left w U) /\\ data_s c' = data.\n",
        "        n <= left w U /\\ data_s c' = data.\n",
        "gives_feed", "Cannot find witness"),
    # What is left to do is counted without the data still to write,
    # so that the bound is the bytes of the stream alone.
    "bound-forgets-the-data": (
        "CallGives",
        "          (used0 + length U - length rest) + 4\n"
        "          + (length data - length (data_s c))\n",
        "          (used0 + length U - length rest) + 4\n",
        "body_step", "Cannot find witness"),
    # While the stream has not ended, the bytes taken are said to be
    # fewer than the Deflate stream's, where they may be all of them.
    "all-taken-is-the-end": (
        "CallGives",
        "    length Tb <= used.\n",
        "    length Tb < used.\n",
        "took_within", "Cannot find witness"),
    # For any input, the loop is said to make no more calls than the
    # bytes taken and the bytes written, without the one more.
    "any-input-without-the-one": (
        "CallAny",
        "    n + length U2 + length (wdata w)\n"
        "    <= length U + length (wdata w2) + 1.\n",
        "    n + length U2 + length (wdata w)\n"
        "    <= length U + length (wdata w2).\n",
        "calls_within_taken_and_written", "Cannot find witness"),
    # A call given no room is said to have written when it stops for
    # want of room.
    "writes-with-no-room": (
        "CallAny",
        "    well_placed p -> 0 < room ->\n",
        "    well_placed p -> 0 <= room ->\n",
        "call_takes_or_writes", "while it is expected to have type"),
    # The function with room is said to stop for want of room only with
    # none left, and a call that refuses is said to as well.
    "refuses-only-with-no-room": (
        "CallAny",
        "  (stop = RFull -> room' = 0).\nProof.\n  induction fuel",
        "  (stop = RRefused -> room' = 0).\nProof.\n  induction fuel",
        "go_room_room", "No applicable tactic"),
    # A call that could do nothing is said to have stopped for want of
    # room, where it wants input.
    "nothing-done-is-want-of-room": (
        "CallAny",
        "    given = [] /\\ stop = ZWants.\n",
        "    given = [] /\\ stop = ZFull.\n",
        "nothing_done_only_with_nothing_given", "Unable to unify"),
    # The design's caller is said to make no more calls than the bytes
    # taken and the bytes written, without the one more.
    "the-design-caller-without-the-one": (
        "CallAny",
        "    n + length U2 + length (wdata w) <= length U"
        " + length (wdata w2) + 1.\n",
        "    n + length U2 + length (wdata w) <= length U"
        " + length (wdata w2).\n",
        "ok_calls_within_taken_and_written", "Cannot find witness"),
    # The symbol of a distance is refused with no bit given, where the
    # code has no symbol in it: zlib waits for a bit.  The fourth
    # timing, turned off.
    "distance-refused-with-no-bit": (
        "Timing",
        "  | [] => match read_symbol table [] with Bad => Short | r => r end\n",
        "  | [] => read_symbol table []\n",
        "no_distance_code_waits", "Unable to unify"),
    # The design's caller is said to end a stream a call sooner than
    # the bound.
    "one-caller-one-call-under": (
        "OneCaller",
        "    n <= used + length data + 1 /\\ data_f c' = data.\n",
        "    n <= used + length data /\\ data_f c' = data.\n",
        "decoded_ok", "Cannot find witness"),
    # A call is said to answer with a count that is only as many as the
    # bits, where it needs one more.
    "a-count-of-only-the-bits": (
        "TotalCalls",
        "  length bits < fuel -> good (p, []) ->\n",
        "  length bits <= fuel -> good (p, []) ->\n",
        "room_has_fuel", "Cannot find witness"),
    # The two bytes after the header of the stream of aa are said to
    # settle another letter than the function reads from them.
    "another-letter-settled": (
        "Settles",
        "      apply (starts_with [75; 76]%Z 0 [97%Z] t data); [|exact Hd].\n",
        "      apply (starts_with [75; 76]%Z 0 [98%Z] t data); [|exact Hd].\n",
        "aa_start_is_settled", "Unable to unify"),
    # The byte after the lengths of a stored block is said to be other
    # than the byte the function gives out.
    "stored-byte-changed": (
        "Settles",
        "  | Some (x :: _) => (x =? b)%Z\n",
        "  | Some (x :: _) => (x =? b + 1)%Z\n",
        "first_is_each", "Unable to unify"),
    # The function is said to settle the next byte with a rule that is
    # not zlib's: one that stops as soon as the room is used up.
    "settles-with-another-rule": (
        "CallSettles",
        "  go_room how as_zlib fuel p out pend far bits room\n"
        "  = Some (RFull, k', bits', room') ->\n",
        "  go_room how {| reads_on := false; stored_waits := true;"
        " far_waits := true |}\n"
        "    fuel p out pend far bits room\n"
        "  = Some (RFull, k', bits', room') ->\n",
        "go_room_full", "No primitive equality found"),
    # The next byte of input is said to be the byte after the next byte
    # of the data.
    "settles-the-byte-after": (
        "CallSettles",
        "     exists b, hd_error more = Some b /\\ nth_error d (length O) = Some b).\n"
        "\nSection Settles.",
        "     exists b, hd_error more = Some b /\\"
        " nth_error d (S (length O)) = Some b).\n"
        "\nSection Settles.",
        "state_settles", "Found no subterm matching"),
    # A state at any place, with nothing waiting, is said to settle the
    # next byte.
    "settles-at-any-place": (
        "CallSettles",
        "    pending k <> [] \\/ passed_far k = true \\/"
        " is_data (place_of k) = true ->\n"
        "    settled how T (written k).",
        "    pending k <> [] \\/ passed_far k = true \\/ True ->\n"
        "    settled how T (written k).",
        "state_settles", "cannot unify"),
    # The byte that waits is said to be the first byte of the data, not
    # the next.
    "settles-the-first-byte": (
        "CallSettles",
        "  (exists b, forall more d u,\n"
        "     inflate_as how (T ++ more) = Decoded d u ->\n"
        "     nth_error d (length O) = Some b) \\/",
        "  (exists b, forall more d u,\n"
        "     inflate_as how (T ++ more) = Decoded d u ->\n"
        "     nth_error d 0 = Some b) \\/",
        "state_settles", "Cannot find witness"),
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
