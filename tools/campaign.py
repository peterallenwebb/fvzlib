#!/usr/bin/env python3
"""Campaign: many nearly valid inputs, through zlib and the decoders.

This is not part of the build.  It is the second tier of the differential
test that docs/design/milestone-2.md describes: far more inputs than Rocq
can run, through the decoders as the OCaml program that Rocq extracts
from them.

The inputs are made from seeds by small changes.  The seeds are

  * for raw Deflate, the inputs of the fixed set that are made by hand,
    are streams zlib made, or are valid streams made by following the
    rules of the relation (tools/deflate_differential.py);
  * for the zlib stream, the cases made by hand, the streams compress2
    made, and the cases of Deflate with a header
    (tools/zlib_differential.py).

An input is a seed with one, two or three changes, each one of

    flip    one bit changed
    flip2   two bits changed
    set     one byte given another value
    drop    one byte taken out
    add     one byte put in
    cut     one bit changed, and the end cut off
    join    the beginning of the input and the end of another seed

A seed is drawn with a weight that is the square root of its length.
tools/nearly_valid.py makes the changes.
Everything is drawn with generators seeded from --seed, so a run can be
made again.  The work is done in shards of SHARD inputs, half of them raw
Deflate and half zlib streams, each shard in a process of its own.

Each input is given to

  * zlib, in the three builds that `make differential` made.  Raw
    Deflate goes to inflate, everything at once and a byte at a time, and
    to puff.  A zlib stream goes to inflate after inflateInit, both ways,
    and to uncompress2 and uncompress;
  * the decoder of the RFCs' reading and the decoder of zlib's reading,
    as the extracted program.

It reports

  * anything that stops a program of zlib's side: a crash, or a report
    from the address or undefined-behavior checker.  Each such input is
    written to the run's `findings` directory;
  * inputs on which the three builds, or the two ways of calling inflate,
    or inflate and uncompress, answer differently;
  * inputs that zlib and puff do not both decode, or decode differently;
  * inputs on which zlib and the decoder of zlib's reading differ: one
    decodes and the other does not, or they decode to other data or from
    another number of bytes, or disagree on a dictionary.  Each is a
    difference that is not known yet.  There should be none;
  * inputs on which zlib and the decoder of the RFCs' reading differ so,
    with the known difference that accounts for each.  For these the
    program is run again with one field at a time taken from zlib's
    reading;
  * inputs that one of zlib and a decoder answers invalid and the other
    incomplete, by count.  That is not a failure;
  * inputs that the decoder of zlib's reading answers invalid while zlib
    asks for more.  If invalid means that no stream begins with the
    bytes, zlib must not decode any continuation of one.  Each is
    continued in three ways, with CONTINUED bytes of zeros, of ones, and
    of random bits, and given to zlib again.

What is trusted.  The extracted program is not proven to do what the Rocq
decoders do.  `make differential` ties the two on the fixed set, and this
script requires that the program it runs is the one the last `make
differential` built: its SHA-256 must be the one in build/differential.txt.
The four decoders with one field from zlib's reading are tied to nothing.
They are used only to name the known difference behind a disagreement.

Run it inside the toolchain container, after `make differential`:

    tools/in-container.sh python3 -B tools/campaign.py --inputs 1000000

What a run writes.  A directory under build/campaign, named by the seed,
the number of inputs and the first twelve characters of the extracted
program's SHA-256: the report, the inputs of each event in the files
events-deflate.txt and events-zlib.txt, in the order of the events' names
and then of the inputs' shards and numbers, and the inputs that stop a
program.  So two runs of the same inputs write the same events files,
byte for byte, if they find the same.  If there is a report in that
directory already the script stops, unless it is given --replace.

build/ is not tracked, and `make clean` removes it.  The reports of the
runs that the record cites, and the inputs behind their differences, are
kept in tests/campaign, which tools/check_campaign.py checks.
tools/check_campaign_inputs.py gives those inputs to zlib and the
decoders again, in every full build.

With --swap the script takes the decoder of the RFCs' reading for the
decoder of zlib's reading.  That is for testing the script: the known
differences must then be reported as differences that are not known.

A finding from this script may bear on security.  Its output is under
build/, which is not tracked.  See "Findings that may bear on security" in
docs/design/milestone-2.md before anything from it is committed.
"""
import argparse
import collections
import concurrent.futures
import hashlib
import math
import os
import pathlib
import random
import subprocess
import sys
import time

import deflate_differential as dd
import extracted
import nearly_valid
import zlib_differential as zd

ROOT = pathlib.Path(__file__).resolve().parent.parent
BUILD = ROOT / "build"
WORK = BUILD / "differential"
BUILDS = ("pristine", "patched", "checked")
PROGRAM = WORK / "extracted" / extracted.PROGRAM
KINDS = ("deflate", "zlib")
HARNESS = {"deflate": dd.HARNESS, "zlib": zd.HARNESS}
CHANGES = nearly_valid.CHANGES
SHARD = 2000            # inputs in one shard
MOST_DATA = 20000       # the decoders are not run where zlib gives more
CONTINUED = 600         # bytes put after an input, to continue it
NOTES = ("R1a", "R1b", "R2", "R4")
KEPT = 40               # inputs of one kind of event kept from a shard
# What is always in the report, with its count, though the count be zero.
ALWAYS = {
    "deflate": ("zlib and puff decode differently",),
    "zlib": ("inflate and uncompress answer differently",),
    "both": ("the three builds answer differently",
             "the two ways of calling inflate answer differently",
             "the decoders did not finish in time",
             "zlib and the decoder of zlib's reading differ",
             "accounted for by no known difference",
             "zlib decodes a continuation of what the decoder calls "
             "invalid"),
}


class Failed(Exception):
    pass


# ---- the inputs -----------------------------------------------------------

def seeds_of(kind):
    """(name, bytes) for each seed of a kind of input."""
    if kind == "deflate":
        _, fixed = dd.fixed_set()
        cases = [c for c in fixed if c.source in ("hand", "stream")
                 or c.source == "generated" and c.kind == "decoded"]
    else:
        rows = [line.split() for line in
                (WORK / "zlib-streams-pristine.txt").read_text().splitlines()]
        asked = zd.requests()
        if [r[0] for r in rows] != [name for name, _, _ in asked]:
            raise Failed("the streams that `make differential` had zlib "
                         "make are not the ones this script expects")
        made = [(name, data, bytes.fromhex(row[1]))
                for (name, _, data), row in zip(asked, rows)]
        cases = (zd.read_cases(zd.CASES.read_text())
                 + [c for c in zd.from_streams(made) if c.source == "stream"]
                 + zd.wrapped()[1])
    return [(c.name, c.input) for c in cases if c.input]


def place(name):
    """Where an input is in a run, from its name: its shard and its
    number in the shard."""
    shard, _, number = name[1:].partition("_")
    return int(shard), int(number)


def inputs_of(kind, seed, shard, count, seeds):
    """The inputs of one shard: name -> (how it was made, bytes).  No two
    have the same bytes, and none is a seed."""
    rng = random.Random(f"{seed}:{kind}:{shard}")
    return {f"{kind[0]}{shard}_{n}": one
            for n, one in enumerate(nearly_valid.draw(rng, count, seeds))}


# ---- zlib's side ----------------------------------------------------------

def harness(build, kind, lines):
    env = dict(os.environ)
    env["ASAN_OPTIONS"] = "detect_leaks=0:abort_on_error=0"
    env["UBSAN_OPTIONS"] = "print_stacktrace=1:halt_on_error=1"
    return subprocess.run([f"./{HARNESS[kind]}"], cwd=WORK / build, env=env,
                          input="".join(lines), text=True, timeout=3600,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def rows_of(build, kind, lines, findings):
    """What the harness prints for each line: name -> the words after it.
    An input that stops the harness is put in `findings`, and gets no
    row."""
    out = harness(build, kind, lines)
    if out.returncode == 0 and not out.stderr:
        rows = [line.split() for line in out.stdout.splitlines()]
        if [r[0] for r in rows] != [line.split()[0] for line in lines]:
            raise Failed(f"{HARNESS[kind]} did not print one line for "
                         f"each input")
        return {r[0]: r[1:] for r in rows}
    if len(lines) == 1:
        findings.append((build, lines[0], out.returncode, out.stderr))
        return {}
    half = len(lines) // 2
    return {**rows_of(build, kind, lines[:half], findings),
            **rows_of(build, kind, lines[half:], findings)}


def zlib_answer(kind, name, words):
    """zlib's answer from one row of a harness, and puff's for raw
    Deflate.  If zlib's ways of being called do not agree, the answer is
    None and the third value says how."""
    if len(words) != 3:
        raise Failed(f"cannot read the harness: {name} {words[:3]}")
    if kind == "deflate":
        whole, pieces, puff = (dd.answer_of(w, name) for w in words)
        if whole != pieces:
            return None, puff, "the two ways of calling inflate"
        return whole, puff, None
    whole, pieces, by_uncompress = (zd.answer_of(w, name) for w in words)
    if whole != pieces:
        return None, None, "the two ways of calling inflate"
    if whole.kind == "huge":
        return whole, None, None
    expected = (whole if whole.kind == "decoded"
                else zd.Answer("returns", why=str(zd.Z_DATA_ERROR)))
    if by_uncompress != expected:
        return None, None, "inflate and uncompress"
    return whole, None, None


# ---- the decoders ---------------------------------------------------------

def program(mode, lines, unfinished):
    """What the extracted program prints for each line: name -> answers.
    A line it does not finish in time is put in `unfinished`."""
    try:
        out = subprocess.run([str(PROGRAM), mode], input="".join(lines),
                             text=True, timeout=120 + len(lines),
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                             preexec_fn=extracted.raise_stack)
    except subprocess.TimeoutExpired:
        if len(lines) == 1:
            unfinished.append(lines[0].split()[0])
            return {}
        half = len(lines) // 2
        return {**program(mode, lines[:half], unfinished),
                **program(mode, lines[half:], unfinished)}
    if out.returncode != 0 or out.stderr:
        raise Failed(f"the extracted program exited with status "
                     f"{out.returncode}\n{out.stderr[-2000:]}")
    rows = [line.split() for line in out.stdout.splitlines()]
    if [r[0] for r in rows] != [line.split()[0] for line in lines]:
        raise Failed("the extracted program did not print one line for "
                     "each input")
    return {r[0]: [extracted.answer_of(w, r[0]) for w in r[1:]]
            for r in rows}


def same_decoding(a, b):
    """Whether two answers decode alike: both decode, to the same data
    from the same number of bytes, or both ask for the same dictionary,
    or neither does either."""
    if (a.kind == "decoded") != (b.kind == "decoded"):
        return False
    if a.kind == "decoded":
        return (a.data, a.used) == (b.data, b.used)
    if (a.kind == "dictionary") != (b.kind == "dictionary"):
        return False
    return a.kind != "dictionary" or a.id == b.id


def self_test():
    """The comparison can tell answers apart."""
    make = extracted.Answer
    one = make("decoded", used=3, data=b"a")
    asks = make("dictionary", id=7)
    alike = [(one, dd.Answer("decoded", used=3, data=b"a")),
             (make("invalid"), dd.Answer("incomplete")),
             (make("invalid"), dd.Answer("invalid", why="x")),
             (asks, zd.Answer("dictionary", id=7))]
    apart = [(one, dd.Answer("decoded", used=4, data=b"a")),
             (one, dd.Answer("decoded", used=3, data=b"b")),
             (one, dd.Answer("invalid", why="x")),
             (make("incomplete"), dd.Answer("decoded", used=0, data=b"")),
             (asks, zd.Answer("dictionary", id=8)),
             (asks, zd.Answer("invalid", why="x")),
             (make("invalid"), zd.Answer("dictionary", id=7))]
    if (not all(same_decoding(a, b) for a, b in alike)
            or any(same_decoding(a, b) for a, b in apart)):
        raise Failed("self-test: the comparison of answers is wrong")


# ---- one shard ------------------------------------------------------------

SEEDS = {}


def run_shard(kind, seed, shard, count, swap):
    """Make the inputs of a shard, run everything on them, and return
    what was seen: counts, and the inputs of each kind of event."""
    if kind not in SEEDS:
        SEEDS[kind] = seeds_of(kind)
    inputs = inputs_of(kind, seed, shard, count, SEEDS[kind])
    seen = run_inputs(kind, inputs, swap,
                      random.Random(f"{seed}:{kind}:{shard}:continued"))
    return dict(seen, shard=shard)


def run_inputs(kind, inputs, swap, rng, kept=KEPT):
    """Run everything on inputs, name -> (how it was made, bytes), and
    return what was seen: counts, and the inputs of each kind of event,
    `kept` of them at most.  `rng` draws the random bytes that an input
    is continued with.  tools/check_campaign_inputs.py calls this too,
    for the inputs kept from the campaigns."""
    lines = {name: f"{name} {data.hex() or '-'}\n"
             for name, (_, data) in inputs.items()}
    counts, messages = collections.Counter(), collections.Counter()
    events, findings, clock = [], [], collections.Counter()
    for what in ALWAYS[kind] + ALWAYS["both"]:
        counts[what] = 0

    def event(what, name, said):
        counts[what] += 1
        if sum(1 for e in events if e[0] == what) < kept:
            made_by, data = inputs[name]
            events.append((what, name, made_by, data.hex(), said))

    # ---- zlib's side ----
    began = time.time()
    rows = {build: rows_of(build, kind, list(lines.values()), findings)
            for build in BUILDS}
    clock["zlib"] += time.time() - began
    stopped = {line.split()[0] for _, line, _, _ in findings}
    counts["inputs"] = len(inputs)
    counts["bytes"] = sum(len(data) for _, data in inputs.values())
    counts["stop a program of zlib's side"] = len(stopped)
    zlib, puff = {}, {}
    for name in inputs:
        if name in stopped:
            continue
        if len({tuple(rows[build][name]) for build in BUILDS}) != 1:
            event("the three builds answer differently", name,
                  " / ".join(" ".join(rows[b][name])[:200] for b in BUILDS))
            continue
        answer, by_puff, apart = zlib_answer(kind, name, rows["patched"][name])
        if apart:
            event(f"{apart} answer differently", name,
                  " ".join(rows["patched"][name])[:300])
        elif answer.kind == "huge":
            counts["more output than the harness has room for"] += 1
        else:
            zlib[name], puff[name] = answer, by_puff
            counts[f"zlib: {answer.kind}"] += 1
            if answer.kind == "invalid":
                messages[answer.why] += 1
            if by_puff is not None and by_puff.kind == "huge":
                continue
            if by_puff is not None and not same_decoding(by_puff, answer):
                event("zlib and puff decode differently", name,
                      f"zlib {answer}, puff {by_puff}")

    # ---- the decoders ----
    names = [n for n in zlib if not (zlib[n].kind == "decoded"
                                     and len(zlib[n].data) > MOST_DATA)]
    counts["not given to the decoders, for too much data"] = (
        len(zlib) - len(names))
    began = time.time()
    unfinished = []
    answers = program(kind, [lines[n] for n in names], unfinished)
    clock["decoders"] += time.time() - began
    for name in unfinished:
        event("the decoders did not finish in time", name, str(zlib[name]))
    names = [n for n in names if n in answers]
    counts["given to the decoders"] = len(names)
    if swap:
        answers = {n: [a[0], a[0]] for n, a in answers.items()}
    against, continue_these = [], []
    for name in names:
        by_model, by_reading = answers[name]
        z = zlib[name]
        if not same_decoding(by_reading, z):
            event("zlib and the decoder of zlib's reading differ", name,
                  f"zlib {z}, the decoder {by_reading}")
        if not same_decoding(by_model, z):
            against.append(name)
        for who, answer in (("zlib's reading", by_reading),
                            ("the RFCs' reading", by_model)):
            if (z.kind in ("invalid", "incomplete") and answer.kind
                    in ("invalid", "incomplete") and z.kind != answer.kind):
                counts[f"zlib {z.kind}, the decoder of {who} "
                       f"{answer.kind}"] += 1
        if by_reading.kind == "invalid" and z.kind == "incomplete":
            continue_these.append(name)

    # ---- which known difference ----
    counts["zlib and the decoder of the RFCs' reading differ"] = len(against)
    if against:
        began = time.time()
        with_field = program(f"{kind}-fields", [lines[n] for n in against],
                             unfinished)
        clock["decoders"] += time.time() - began
        for name in against:
            z = zlib[name]
            fixes = [note for note, answer
                     in zip(NOTES, with_field.get(name, []))
                     if same_decoding(answer, z)]
            if fixes:
                why = " or ".join(fixes) + " alone"
            elif same_decoding(answers[name][1], z):
                why = "several known differences together"
            else:
                why = "no known difference"
            event(f"accounted for by {why}", name,
                  f"zlib {z}, the decoder {answers[name][0]}")

    # ---- invalid for the decoder, and zlib asks for more ----
    counts["continued, where the decoder says invalid and zlib asks for "
           "more"] = len(continue_these)
    if continue_these:
        more = {}
        for name in continue_these:
            data = inputs[name][1]
            for label, tail in (("zeros", bytes(CONTINUED)),
                                ("ones", bytes([255]) * CONTINUED),
                                ("random", rng.randbytes(CONTINUED))):
                more[f"{name}+{label}"] = f"{name}+{label} " \
                                          f"{(data + tail).hex()}\n"
        began = time.time()
        again = {build: rows_of(build, kind, list(more.values()), findings)
                 for build in ("patched", "checked")}
        clock["zlib"] += time.time() - began
        for long_name, words in again["patched"].items():
            if any(w.startswith("decoded") for w in words[:2]):
                event("zlib decodes a continuation of what the decoder "
                      "calls invalid", long_name.split("+")[0],
                      f"{long_name}: {' '.join(words)[:300]}")

    hashes = b"".join(hashlib.blake2b(data, digest_size=8).digest()
                      for _, data in inputs.values())
    stops = [(build, line.split()[0],
              inputs.get(line.split()[0].split("+")[0], ("?", b""))[0],
              line.split()[1], status, stderr[-6000:])
             for build, line, status, stderr in findings]
    return dict(kind=kind, counts=counts, messages=messages,
                events=events, stops=stops, hashes=hashes, clock=clock)


# ---- the run --------------------------------------------------------------

def built():
    """The SHA-256 of the extracted program.  Fails unless zlib's
    harnesses are built, and the program is the one that the last `make
    differential` built and checked."""
    for build in BUILDS:
        for kind in KINDS:
            if not (WORK / build / HARNESS[kind]).exists():
                raise Failed("run `make differential` first")
    record = BUILD / "differential.txt"
    digest = (hashlib.sha256(PROGRAM.read_bytes()).hexdigest()
              if PROGRAM.exists() else None)
    if (digest is None or not record.exists()
            or f"SHA-256 is {digest}" not in record.read_text()):
        raise Failed("the extracted program is not the one the last `make "
                     "differential` built and checked; run it again")
    return digest


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--inputs", type=int, default=20000)
    parser.add_argument("--seed", type=int, default=1)
    # Half the processors the system counts, as tools/check_model_mutants.py
    # takes.  On the laptop that counts each of its 8 cores twice, 16 copies
    # of the extracted program at once were measured on 2026-12-07 to do no
    # more work than 8.
    parser.add_argument("--jobs", type=int,
                        default=max(1, (os.cpu_count() or 2) // 2))
    parser.add_argument("--swap", action="store_true")
    parser.add_argument("--replace", action="store_true",
                        help="write over the report of an earlier run of "
                             "the same seed, inputs and program")
    args = parser.parse_args()
    digest = built()
    self_test()
    where = BUILD / "campaign" / (f"seed-{args.seed}-n{args.inputs}"
                                  f"-{digest[:12]}"
                                  + ("-swap" if args.swap else ""))
    if (where / "report.txt").exists() and not args.replace:
        print(f"campaign: ERROR there is a report of such a run already, "
              f"in {where.relative_to(ROOT)}; move it away, or give "
              f"--replace to write over it")
        return 1
    (where / "findings").mkdir(parents=True, exist_ok=True)
    for old in list((where / "findings").iterdir()):
        old.unlink()
    began = time.time()
    report = []

    def say(line):
        report.append(line)
        print(f"campaign: {line}", flush=True)

    shards = [(KINDS[n % 2], args.seed, n // 2, SHARD, args.swap)
              for n in range(math.ceil(args.inputs / SHARD))]
    say(f"seed {args.seed}: {len(shards)} shards of {SHARD} inputs, "
        f"{args.jobs} processes at a time")
    if args.swap:
        say("A TEST OF THE SCRIPT: the decoder of the RFCs' reading is "
            "taken for the decoder of zlib's reading")
    say(f"the extracted program's SHA-256 is {digest}, as in "
        f"build/differential.txt")
    for kind in KINDS:
        seeds = seeds_of(kind)
        say(f"{kind}: {len(seeds)} seeds, {sum(len(d) for _, d in seeds)} "
            f"bytes")

    counts = {kind: collections.Counter() for kind in KINDS}
    messages = {kind: collections.Counter() for kind in KINDS}
    events = {kind: collections.defaultdict(list) for kind in KINDS}
    stops, clock, seen, made = [], collections.Counter(), set(), 0
    with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
        tasks = [pool.submit(run_shard, *shard) for shard in shards]
        for done, task in enumerate(
                concurrent.futures.as_completed(tasks), 1):
            result = task.result()
            kind = result["kind"]
            counts[kind].update(result["counts"])
            messages[kind].update(result["messages"])
            clock.update(result["clock"])
            stops.extend(result["stops"])
            for what, *rest in result["events"]:
                events[kind][what].append(rest)
            hashes = result["hashes"]
            seen.update(hashes[i:i + 8] for i in range(0, len(hashes), 8))
            made += result["counts"]["inputs"]
            if done % max(1, len(shards) // 20) == 0:
                print(f"campaign: ... {done} of {len(shards)} shards, "
                      f"{made} inputs, {round(time.time() - began)} "
                      f"seconds, {len(stops)} stops", flush=True)

    # ---- the report ----
    say(f"inputs: {made}, of which {len(seen)} have different bytes, in "
        f"{round(time.time() - began)} seconds")
    for n, (build, name, made_by, data, status, stderr) in enumerate(stops):
        (where / "findings" / f"{n}-{build}-{name}.txt").write_text(
            f"build: {build}\nexit status: {status}\ninput: {name}, "
            f"{made_by}\n{data}\n\n{stderr}")
    say(f"inputs that stop a program of zlib's side, by a crash or a "
        f"report from a checker: {len({s[1] for s in stops})}")
    for build, name, made_by, _, status, _ in stops[:40]:
        say(f"  {name} ({made_by}): in the {build} build, exit status "
            f"{status}")
    quiet = ("inputs", "bytes", "given to the decoders")
    for kind in KINDS:
        c = counts[kind]
        say(f"{kind}: {c['inputs']} inputs, {c['bytes']} bytes, "
            f"{c['given to the decoders']} given to the decoders")
        for what in sorted(c):
            if what not in quiet:
                say(f"  {c[what]:9} {what}")
        say(f"  zlib's messages: "
            + "; ".join(f"{m}, {t}" for m, t
                        in messages[kind].most_common()))
        lines = []
        for what in sorted(events[kind]):
            for name, made_by, data, said in sorted(
                    events[kind][what], key=lambda e: place(e[0])):
                lines.append(f"{what}\n  {name}: {made_by}\n  {said}\n"
                             f"  {data}\n")
        (where / f"events-{kind}.txt").write_text("".join(lines))
    say(f"time: {round(time.time() - began)} seconds; in programs of "
        f"zlib's side {round(clock['zlib'])} processor seconds, in the "
        f"decoders {round(clock['decoders'])}")
    (where / "report.txt").write_text("\n".join(report) + "\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (Failed, dd.Failed, extracted.Failed) as e:
        print(f"campaign: ERROR {e}")
        sys.exit(1)
