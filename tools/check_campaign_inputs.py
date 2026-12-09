#!/usr/bin/env python3
"""Give the inputs kept from the campaigns to zlib and the decoders again.

tests/campaign holds the inputs on which a campaign found that zlib and
the decoder of the RFCs' reading differ, each with the known difference
that accounts for it and with what was answered.  tools/check_campaign.py
checks that those files agree with one another, and runs nothing.  This
runs them.

Each kept input is given to

  * zlib, in the three builds that `make differential` made, called in
    every way a campaign calls it;
  * the decoder of the RFCs' reading and the decoder of zlib's reading,
    as the extracted program, and that program again with one field at a
    time taken from zlib's reading.

That is done by the code a campaign runs, run_inputs of tools/campaign.py,
so this check and a campaign cannot come to judge an input differently.

It fails unless, for every kept input,

  * zlib and the decoder of the RFCs' reading answer what the file says
    they answered, word for word;
  * the same known difference accounts for it as the file names;
  * nothing else is seen of it: it stops no program of zlib's side, the
    three builds and the ways of calling zlib agree on it, zlib and the
    decoder of zlib's reading do not differ on it, the decoders finish,
    and zlib decodes no continuation of it that the decoder of zlib's
    reading calls invalid.

So a change to the decoders, to zlib's patches, or to the way a
difference is accounted for, that makes the kept record untrue of the
present programs, fails the build.

What it does not show.  The kept inputs are only those on which the two
differ.  That they still differ, and for the same reason, says nothing of
the inputs on which a campaign found them to agree: those are not kept.
The extracted program is tied to the Rocq decoders on the fixed set only,
as tools/extracted.py says.  The four decoders with one field from zlib's
reading are tied to nothing.

With --swap the decoder of the RFCs' reading is taken for the decoder of
zlib's reading.  That is for testing this script by hand: it must then
fail.

An input that stops a program here may bear on security.  See "Findings
that may bear on security" in docs/design/milestone-2.md.

Run it inside the toolchain container, after `make differential`.

Usage: tools/check_campaign_inputs.py [--jobs N] [--swap]
"""
import argparse
import collections
import concurrent.futures
import os
import random
import sys
import time

import campaign
import check_campaign as record
import deflate_differential as dd
import extracted

KINDS = campaign.KINDS
CHUNK = 200             # inputs given to the programs at a time
DIFFER = record.DIFFER
OTHER = "zlib and the decoder of zlib's reading differ"


class Failed(Exception):
    pass


def kept_of(kind):
    """The inputs kept of a kind: (the known difference that accounts for
    it, name, how it was made, what was answered, bytes in hex)."""
    path = record.KEPT / f"differences-{kind}.txt"
    if not path.exists():
        raise Failed(f"no {path.name} in tests/campaign")
    text = path.read_text()
    record.differences_of(path.name, kind, text)
    lines = text.split("\n")
    entries = []
    for at in range(0, len(lines) - 1, 4):
        what, made, said, data = lines[at:at + 4]
        name, _, made_by = made[2:].partition(": ")
        entries.append((what, name, made_by, said[2:], data[2:]))
    return entries


def run_chunk(kind, chunk, swap):
    inputs = {name: (made_by, bytes.fromhex(data))
              for _, name, made_by, _, data in chunk}
    return campaign.run_inputs(kind, inputs, swap,
                               random.Random(f"kept:{kind}:{chunk[0][1]}"),
                               kept=len(inputs))


def judge(kind, entries, results):
    """Fail unless what was seen of the kept inputs is what is kept of
    them, and nothing more."""
    counts, seen, stops = collections.Counter(), {}, []
    for result in results:
        counts.update(result["counts"])
        stops.extend(result["stops"])
        for what, name, _, _, said in result["events"]:
            seen.setdefault(name, []).append((what, said))
    if stops:
        raise Failed(
            f"{kind}: {len({s[1] for s in stops})} kept inputs stop a "
            f"program of zlib's side.  This may bear on security: see "
            f"docs/design/milestone-2.md before it is written anywhere.\n"
            + "\n".join(f"  {name}: in the {build} build, exit status "
                        f"{status}"
                        for build, name, _, _, status, _ in stops[:20]))
    for what, name, _, said, _ in entries:
        now = seen.pop(name, [])
        if now != [(what, said)]:
            raise Failed(
                f"{kind}: {name} is kept as\n    {what}\n    {said}\n"
                f"  and now it is\n"
                + ("\n".join(f"    {w}\n    {s}" for w, s in now)
                   or "    not an input on which anything is seen"))
    if seen:
        raise Failed(f"{kind}: something is seen of inputs that are not "
                     f"kept: {', '.join(sorted(seen)[:10])}")
    for what, wanted in ([("inputs", len(entries)),
                          ("given to the decoders", len(entries)),
                          (DIFFER, len(entries))]
                         + [(w, 0) for w in campaign.ALWAYS[kind]
                            + campaign.ALWAYS["both"]]):
        if counts[what] != wanted:
            raise Failed(f"{kind}: {counts[what]} and not {wanted}: {what}")


def self_test():
    """A run that does not bear the record out must be refused, and one
    that does must not.  Return the number of wrong ones tried."""
    r2, r4 = "accounted for by R2 alone", "accounted for by R4 alone"
    said = "zlib decoded, the decoder invalid"
    entries = [(r2, "d0_7", "a~flip", said, "00ff"),
               (r4, "d3_1", "b~set", said, "01")]

    def result(events, stops=(), given=2):
        counts = collections.Counter(
            {"inputs": 2, "given to the decoders": given, DIFFER: 2})
        return [dict(counts=counts, stops=list(stops),
                     events=[(what, name, "", "", s)
                             for what, name, s in events])]

    good = [(r2, "d0_7", said), (r4, "d3_1", said)]
    try:
        judge("deflate", entries, result(good))
    except Failed as e:
        raise SystemExit(f"campaign inputs: ERROR self-test: a run that "
                         f"bears the record out is refused: {e}")
    bad = [
        result([(r4, "d0_7", said), (r4, "d3_1", said)]),
        result([(r2, "d0_7", "zlib invalid, the decoder invalid"), good[1]]),
        result(good[:1]),
        result(good + [(OTHER, "d3_1", said)]),
        result(good + [(r2, "d9_9", said)]),
        result(good, stops=[("checked", "d0_7", "a~flip", "00ff", 1, "")]),
        result(good, given=1),
    ]
    for wrong in bad:
        try:
            judge("deflate", entries, wrong)
        except Failed:
            continue
        raise SystemExit("campaign inputs: ERROR self-test: a run that does "
                         "not bear the record out is not refused")
    return len(bad)


def main():
    parser = argparse.ArgumentParser()
    # Half the processors the system counts, as tools/campaign.py takes.
    parser.add_argument("--jobs", type=int,
                        default=max(1, (os.cpu_count() or 2) // 2))
    parser.add_argument("--swap", action="store_true")
    args = parser.parse_args()

    def say(line):
        print(f"campaign inputs: {line}", flush=True)

    ways = self_test()
    campaign.self_test()
    digest = campaign.built()
    began = time.time()
    if args.swap:
        say("A TEST OF THE SCRIPT: the decoder of the RFCs' reading is taken "
            "for the decoder of zlib's reading.  It must fail")
    kept = {kind: kept_of(kind) for kind in KINDS}
    chunks = [(kind, kept[kind][at:at + CHUNK], args.swap)
              for kind in KINDS for at in range(0, len(kept[kind]), CHUNK)]
    with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
        results = list(pool.map(run_chunk, *zip(*chunks)))
    clock = collections.Counter()
    for kind in KINDS:
        mine = [r for r in results if r["kind"] == kind]
        judge(kind, kept[kind], mine)
        for r in mine:
            clock.update(r["clock"])
        by = collections.Counter(what for what, *_ in kept[kind])
        say(f"{kind}: {len(kept[kind])} kept inputs given again to zlib in "
            f"{len(campaign.BUILDS)} builds and to the decoders.  Each is "
            f"answered as the record says, and the same known difference "
            f"accounts for it: "
            + ", ".join(f"{n} {what[len(record.ACCOUNTED):]}"
                        for what, n in sorted(by.items())))
    say("none stops a program of zlib's side, and zlib and the decoder of "
        "zlib's reading differ on none")
    say(f"the decoders are the extracted program {digest[:12]}, the one the "
        f"last `make differential` built and checked")
    say(f"self-test: a run that does not bear the record out is refused in "
        f"each of {ways} ways")
    say(f"time: {round(time.time() - began)} seconds, {args.jobs} processes "
        f"at a time; in programs of zlib's side {clock['zlib']:.1f} "
        f"processor seconds, in the decoders {clock['decoders']:.1f}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (Failed, record.Failed, campaign.Failed, dd.Failed,
            extracted.Failed) as e:
        print(f"campaign inputs: ERROR {e}")
        sys.exit(1)
