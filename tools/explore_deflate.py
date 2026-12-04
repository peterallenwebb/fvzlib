#!/usr/bin/env python3
"""Explore: nearly valid Deflate streams, through zlib, puff and the model.

This is not part of the build.  It is a way to look for differences
between zlib 1.4 and the reference decoder that nobody has thought of.

It takes the inputs of the fixed set (tools/deflate_differential.py) as
seeds, and makes many inputs from them by small changes:

    flip    one bit changed
    flip2   two bits changed
    set     one byte given another value
    drop    one byte taken out
    add     one byte put in
    cut     one bit changed, and the end cut off
    join    the beginning of one seed and the end of another

A seed of at most 300 bytes has every one of its bits flipped.  A longer
one has every bit of its first 96 bytes flipped, and some of the rest.
Everything else is drawn with a generator seeded by --seed, so a run can
be made again.

Each input is given to

  * zlib's inflate, in the three builds that `make differential` made,
    everything at once and a byte at a time;
  * puff;
  * the reference decoder, `inflate` of spec/format/DeflateDecode.v;
  * the decoder under zlib's reading, `zlib_inflate` of
    spec/format/DeflateZlibFacts.v.  That reading is what zlib is thought
    to accept, and this script is a way to find out where it is wrong.

It reports

  * anything that stops the harness: a crash, or a report from the address
    or undefined-behavior checker.  Each such input is written to
    build/explore/<run>/findings and left out of the rest;
  * inputs on which the three builds, or the two ways of calling inflate,
    answer differently;
  * inputs that zlib and puff do not both decode, or decode differently;
  * inputs that zlib and the reference decoder do not both decode, with
    the known difference that accounts for each, where one does.  The
    four differences are the four fields of a reading, and the script
    tries the RFC's reading with one field at a time taken from zlib's;
  * inputs that zlib and the decoder under zlib's reading do not both
    decode.  Each is a difference that is not known yet, which makes
    zlib's reading wrong as it is written;
  * inputs that the decoder under zlib's reading answers invalid while
    zlib asks for more.  For this the decoder is also made to require a
    code for the end of the block, as zlib does, which changes no
    decoding.  If
    invalid means that no stream begins with the bytes, zlib must not
    decode any continuation of one.  Each is continued in three ways,
    with 600 bytes of zeros, of ones, and of random bits, and given to
    zlib again.

Run it inside the toolchain container, after `make differential`:

    tools/in-container.sh python3 -B tools/explore_deflate.py

A finding from this script may bear on security.  Its output is under
build/, which is not tracked.  See "Findings that may bear on security" in
docs/design/milestone-2.md before anything from it is committed.
"""
import argparse
import collections
import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys
import time

import deflate_differential as dd

ROOT = pathlib.Path(__file__).resolve().parent.parent
WORK = ROOT / "build" / "differential"
BUILDS = ("pristine", "patched", "checked")
EVERY_BIT = 300         # a seed of at most this many bytes: flip every bit
HEAD = 96               # of a longer one: every bit of this many bytes
CHUNK = 2000            # inputs in one run of the harness
BATCH = 200             # inputs in one file for Rocq
MOST_DATA = 20000       # the model is not run where zlib gives more data
FIELDS = ("check_literal_code", "check_distance_code",
          "distance_code_limit", "length_rows")
NOTES = dict(zip(FIELDS, ("R1a", "R1b", "R2", "R4")))
ZLIB = "zlib_inflate"
# zlib's reading, and a literal and length code must have a code for 256
ZLIB_WITH_END = (
    "(inflate_as {| check_literal_code := fun lens => "
    "check_literal_code zlib_checks lens && negb (Nat.eqb (nth 256%nat lens "
    "0%nat) 0%nat); check_distance_code := check_distance_code zlib_checks; "
    "distance_code_limit := distance_code_limit zlib_checks; "
    "length_rows := length_rows zlib_checks |})")


# ---- the inputs -----------------------------------------------------------

def flipped(data, bit):
    out = bytearray(data)
    out[bit // 8] ^= 1 << (bit % 8)
    return bytes(out)


def mutants(seeds, rng, scale):
    """name -> bytes.  Of two inputs with the same bytes the first is
    kept, and so is no input that is a seed."""
    made, seen = {}, {data for _, data in seeds}

    def add(name, data):
        if data not in seen:
            seen.add(data)
            made[name] = data

    for name, data in seeds:
        bits = 8 * len(data)
        if not bits:
            continue
        if len(data) <= EVERY_BIT:
            which = range(bits)
        else:
            which = list(range(8 * HEAD)) + sorted(
                rng.sample(range(8 * HEAD, bits), 400 * scale))
        for bit in which:
            add(f"{name}~flip.{bit}", flipped(data, bit))
        for _ in range(150 * scale):
            a, b = rng.randrange(bits), rng.randrange(bits)
            if a != b:
                add(f"{name}~flip2.{a}.{b}", flipped(flipped(data, a), b))
        for _ in range(150 * scale):
            at, value = rng.randrange(len(data)), rng.randrange(256)
            add(f"{name}~set.{at}.{value}",
                data[:at] + bytes([value]) + data[at + 1:])
        for _ in range(60 * scale):
            at = rng.randrange(len(data))
            add(f"{name}~drop.{at}", data[:at] + data[at + 1:])
            at, value = rng.randrange(len(data) + 1), rng.randrange(256)
            add(f"{name}~add.{at}.{value}",
                data[:at] + bytes([value]) + data[at:])
            bit, end = rng.randrange(bits), rng.randrange(1, len(data) + 1)
            add(f"{name}~cut.{bit}.{end}", flipped(data, bit)[:end])
    whole = [(n, d) for n, d in seeds if d]
    for _ in range(3000 * scale):
        (a, first), (b, second) = rng.choice(whole), rng.choice(whole)
        i, j = rng.randrange(1, len(first) + 1), rng.randrange(len(second))
        add(f"{a}~join.{i}~{b}.{j}", first[:i] + second[j:])
    return made


# ---- zlib and puff --------------------------------------------------------

def harness(build, lines):
    env = dict(os.environ)
    env["ASAN_OPTIONS"] = "detect_leaks=0:abort_on_error=0"
    env["UBSAN_OPTIONS"] = "print_stacktrace=1:halt_on_error=1"
    return subprocess.run([f"./{dd.HARNESS}"], cwd=WORK / build, env=env,
                          input="".join(lines), text=True, timeout=3600,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def answers_of(build, lines, findings):
    """What the harness prints for each line.  An input that stops the
    harness is put in `findings`, and gets no answer."""
    out = harness(build, lines)
    if out.returncode == 0 and not out.stderr:
        return dict(zip((line.split()[0] for line in lines),
                        out.stdout.splitlines()))
    if len(lines) == 1:
        findings.append((build, lines[0], out.returncode, out.stderr))
        return {}
    half = len(lines) // 2
    return {**answers_of(build, lines[:half], findings),
            **answers_of(build, lines[half:], findings)}


def run_harness(inputs, jobs, findings):
    """build -> name -> (whole, pieces, puff)."""
    lines = [f"{name} {data.hex() or '-'}\n" for name, data in inputs.items()]
    chunks = [lines[i:i + CHUNK] for i in range(0, len(lines), CHUNK)]
    result = {build: {} for build in BUILDS}
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        tasks = {pool.submit(answers_of, build, chunk, findings): build
                 for build in BUILDS for chunk in chunks}
        for task in concurrent.futures.as_completed(tasks):
            for name, line in task.result().items():
                words = line.split()
                if words[0] != name or len(words) != 4:
                    raise dd.Failed(f"cannot read the harness: {line[:80]}")
                result[tasks[task]][name] = tuple(
                    dd.answer_of(w, name) for w in words[1:])
    return result


# ---- the two decoders in Rocq ---------------------------------------------

HEADER = """(* Generated by tools/explore_deflate.py. *)
From Stdlib Require Import ZArith List Bool PrimString.
From fvzlib.format Require Import DeflateDecode DeflateZlibFacts.
From fvzlib.tests.differential Require Import Adler32Harness DeflateHarness.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Set Printing Depth 10000000.
Set Printing Width 100.

(* A case is an input and zlib's answer.  The verdict on a decoder has two
   digits.  The last is its own answer: 0 decoded, 1 invalid, 2 incomplete.
   The first is 1 if it and zlib do not both decode, or decode
   differently. *)
Definition verdict (decoder : list Z -> outcome) (c : case) : Z :=
  match decoder (bytes_of_hex (fst c)), snd c with
  | Decoded data used, Decodes data' used' =>
      if same data (bytes_of_hex data') && (Z.of_nat used =? used')
      then 0 else 10
  | Decoded _ _, _ => 10
  | Invalid, Decodes _ _ => 11
  | Invalid, _ => 1
  | Incomplete, Decodes _ _ => 12
  | Incomplete, _ => 2
  end.

Definition verdicts (decoder : list Z -> outcome) (cases : list case)
  : list Z := map (verdict decoder) cases.
"""


def only(field):
    """The decoder of the RFC's reading, with one field from zlib's."""
    fields = "; ".join(
        f"{f} := {f} {'zlib_checks' if f == field else 'rfc_checks'}"
        for f in FIELDS)
    return f"(inflate_as {{| {fields} |}})"


def verdicts(where, number, cases, decoders, jobs_flags):
    """For each decoder, its verdict on each case, or None for a case
    that Rocq did not finish."""
    name = f"Batch{number}"
    terms = ";\n  ".join(
        f'("{data.hex()}", '
        + (f'Decodes "{z.data.hex()}" {z.used}' if z.kind == "decoded"
           else "Fails") + ")"
        for data, z in cases)
    (where / f"{name}.v").write_text(
        HEADER + f"Definition cases : list case := [\n  {terms}\n].\n"
        + "".join(f"Eval vm_compute in verdicts {d} cases.\n"
                  for d in decoders))
    try:
        out = subprocess.run(["rocq", "compile", *jobs_flags, f"{name}.v"],
                             cwd=where, text=True, timeout=1800,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        lists = re.findall(r"=\s*\[([^\]]*)\]\s*:\s*list Z", out.stdout)
        if out.returncode == 0 and len(lists) == len(decoders):
            found = [[int(x) for x in body.split(";") if x.strip()]
                     for body in lists]
            if all(len(f) == len(cases) for f in found):
                return found
        problem = out.stderr[-2000:]
    except subprocess.TimeoutExpired:
        problem = "too slow"
    if len(cases) == 1:
        if problem != "too slow":
            # One input cannot make a file that does not compile, so this
            # is a mistake in what the script wrote.
            raise dd.Failed(f"Rocq refuses {name}.v:\n{problem}")
        print("explore: Rocq did not finish one input in time")
        return [[None] for _ in decoders]
    half = len(cases) // 2
    first = verdicts(where, f"{number}a", cases[:half], decoders, jobs_flags)
    second = verdicts(where, f"{number}b", cases[half:], decoders,
                      jobs_flags)
    return [a + b for a, b in zip(first, second)]


def run_model(where, cases, decoders, jobs):
    """cases: (name, data, zlib's answer).  name -> a verdict for each
    decoder."""
    flags = ["-Q", str(ROOT / "spec" / "format"), "fvzlib.format",
             "-Q", str(ROOT / "spec" / "api"), "fvzlib.api",
             "-Q", str(WORK / "rocq"), "fvzlib.tests.differential",
             "-Q", ".", "fvzlib.explore"]
    batches = [cases[i:i + BATCH] for i in range(0, len(cases), BATCH)]
    result = {}
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        tasks = {pool.submit(verdicts, where, n,
                             [(d, z) for _, d, z in batch], decoders,
                             flags): batch
                 for n, batch in enumerate(batches)}
        for task in concurrent.futures.as_completed(tasks):
            for at, (name, _, _) in enumerate(tasks[task]):
                result[name] = [found[at] for found in task.result()]
    return result


# ---- the run --------------------------------------------------------------

def kind_of(name):
    return re.search(r"~([a-z0-9]+)\.", name).group(1)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--scale", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    args = parser.parse_args()
    for build in BUILDS:
        if not (WORK / build / dd.HARNESS).exists():
            print("explore: ERROR run `make differential` first")
            return 1
    where = ROOT / "build" / "explore" / f"seed-{args.seed}-x{args.scale}"
    (where / "findings").mkdir(parents=True, exist_ok=True)
    for old in list(where.glob("Batch*")) + list(where.glob(".Batch*")) \
            + list((where / "findings").iterdir()):
        old.unlink()
    began = time.time()
    report = []

    def say(line):
        report.append(line)
        print(f"explore: {line}", flush=True)

    # ---- the inputs ----
    _, fixed = dd.fixed_set()
    seeds = [(c.name, c.input) for c in fixed
             if c.source in ("hand", "stream")]
    inputs = mutants(seeds, random.Random(args.seed), args.scale)
    (where / "inputs.txt").write_text(
        "".join(f"{n} {d.hex() or '-'}\n" for n, d in inputs.items()))
    kinds = collections.Counter(kind_of(n) for n in inputs)
    say(f"seed {args.seed}, scale {args.scale}: {len(inputs)} inputs, "
        f"{sum(len(d) for d in inputs.values())} bytes, from "
        f"{len(seeds)} seeds")
    say("  " + ", ".join(f"{k} {kinds[k]}" for k in sorted(kinds)))

    # ---- zlib and puff ----
    findings = []
    answers = run_harness(inputs, args.jobs, findings)
    stopped = {line.split()[0] for _, line, _, _ in findings}
    for n, (build, line, status, stderr) in enumerate(findings):
        (where / "findings" / f"{n}-{build}.txt").write_text(
            f"build: {build}\nexit status: {status}\ninput: {line}\n{stderr}")
    say(f"inputs that stop the harness, by a crash or a report from a "
        f"checker: {len(stopped)}")
    for name in sorted(stopped):
        say(f"  {name}: in "
            + ", ".join(sorted({b for b, l, _, _ in findings
                                if l.split()[0] == name})))
    names = [n for n in inputs if n not in stopped]

    differ = [n for n in names
              if len({answers[b][n] for b in BUILDS}) != 1]
    say(f"inputs the three builds answer differently: {len(differ)}")
    for name in differ[:20]:
        say(f"  {name}")
    two_ways = [n for n in names if n not in differ
                and answers["patched"][n][0] != answers["patched"][n][1]]
    say(f"inputs inflate answers differently at once and a byte at a "
        f"time: {len(two_ways)}")
    for name in two_ways[:20]:
        whole, pieces, _ = answers["patched"][name]
        say(f"  {name}: {whole} / {pieces}")
    names = [n for n in names if n not in differ and n not in two_ways]
    zlib = {n: answers["patched"][n][0] for n in names}
    puff = {n: answers["patched"][n][2] for n in names}
    huge = [n for n in names if "huge" in (zlib[n].kind, puff[n].kind)]
    say(f"inputs with more output than the harness has room for: "
        f"{len(huge)}")
    names = [n for n in names if n not in huge]
    count = collections.Counter(zlib[n].kind for n in names)
    say(f"zlib: {count['decoded']} decoded, {count['invalid']} invalid, "
        f"{count['incomplete']} incomplete")
    messages = collections.Counter(zlib[n].why for n in names
                                   if zlib[n].kind == "invalid")
    for message, times in messages.most_common():
        say(f"  {times:6} {message}")

    def same_decoding(a, b):
        if "decoded" not in (a.kind, b.kind):
            return True
        return (a.kind, a.data, a.used) == (b.kind, b.data, b.used)

    apart = [n for n in names if not same_decoding(zlib[n], puff[n])]
    say(f"zlib and puff do not both decode, or decode differently: "
        f"{len(apart)}")
    for name in apart[:40]:
        say(f"  {name}: zlib {zlib[name]}, puff {puff[name]}")
    softer = collections.Counter(
        (zlib[n].kind, puff[n].kind) for n in names
        if "decoded" not in (zlib[n].kind, puff[n].kind)
        and zlib[n].kind != puff[n].kind)
    for (z, p), times in softer.items():
        say(f"  zlib {z} and puff {p}: {times}")

    # ---- the model, and zlib's reading ----
    large = [n for n in names if zlib[n].kind == "decoded"
             and len(zlib[n].data) > MOST_DATA]
    say(f"inputs not given to Rocq, for more than {MOST_DATA} bytes of "
        f"data: {len(large)}")
    cases = [(n, inputs[n], zlib[n]) for n in names if n not in large]
    started = time.time()
    found = run_model(where, cases, ["inflate", ZLIB, ZLIB_WITH_END],
                      args.jobs)
    unfinished = [n for n, v in found.items() if None in v]
    say(f"Rocq ran the decoders on {len(cases) - len(unfinished)} inputs "
        f"({round(time.time() - started)} seconds); not finished: "
        f"{len(unfinished)}")
    cases = [c for c in cases if c[0] not in unfinished]

    against_model = [c for c in cases if found[c[0]][0] >= 10]
    against_reading = [c for c in cases if found[c[0]][1] >= 10]
    say(f"zlib and the reference decoder do not both decode, or decode "
        f"differently: {len(against_model)}")
    if against_model:
        single = run_model(where, against_model,
                           [only(f) for f in FIELDS], args.jobs)
        why = collections.Counter()
        for name, _, _ in against_model:
            fixes = [NOTES[f] for f, v in zip(FIELDS, single[name])
                     if v is not None and v < 10]
            if fixes:
                why[" or ".join(fixes) + " alone"] += 1
            elif found[name][1] < 10:
                why["several known differences together"] += 1
            else:
                why["no known difference"] += 1
        for reason, times in why.most_common():
            say(f"  {times:6} accounted for by {reason}")
    say(f"zlib and the decoder under zlib's reading do not both decode, "
        f"or decode differently: {len(against_reading)}")
    lines = []
    for name, data, z in against_reading:
        text = (f"{name}: zlib {z}, under zlib's reading "
                f"{dd.CLASSES[found[name][1] % 10]}, the reference "
                f"decoder {dd.CLASSES[found[name][0] % 10]}")
        lines.append(f"{text}\n  {data.hex()}\n")
    for line in lines[:40]:
        say("  " + line.splitlines()[0])
    (where / "against-zlib-reading.txt").write_text("".join(lines))
    (where / "against-model.txt").write_text("".join(
        f"{n}: zlib {z}, the reference decoder "
        f"{dd.CLASSES[found[n][0] % 10]}\n  {d.hex()}\n"
        for n, d, z in against_model))

    for which, label in ((0, "the reference decoder"),
                         (2, "zlib's reading with the end required")):
        soft = collections.Counter(
            (z.kind, dd.CLASSES[found[n][which] % 10]) for n, _, z in cases
            if z.kind != "decoded" and found[n][which] < 10
            and z.kind != dd.CLASSES[found[n][which] % 10])
        say(f"invalid for one of zlib and {label}, and incomplete for the "
            f"other: {sum(soft.values())}")
        for (z, m), times in soft.items():
            say(f"  zlib {z}, {label} {m}: {times}")
    (where / "soft.txt").write_text("".join(
        f"{n}: zlib {z}, zlib's reading with the end required "
        f"{dd.CLASSES[found[n][2] % 10]}\n  {d.hex()}\n"
        for n, d, z in cases
        if z.kind != "decoded" and found[n][2] < 10
        and z.kind != dd.CLASSES[found[n][2] % 10]))

    # ---- inputs zlib's reading rejects while zlib asks for more ----
    early = [(n, d) for n, d, z in cases
             if z.kind == "incomplete" and found[n][2] == 1]
    rng = random.Random(args.seed + 1000003)
    longer = {}
    for name, data in early:
        longer[f"{name}~then.zeros"] = data + bytes(600)
        longer[f"{name}~then.ones"] = data + b"\xff" * 600
        longer[f"{name}~then.random"] = data + bytes(
            rng.randrange(256) for _ in range(600))
    stops = []
    again = answers_of(
        "checked", [f"{n} {d.hex()}\n" for n, d in longer.items()], stops)
    kinds = collections.Counter(
        dd.answer_of(line.split()[1], name).kind
        for name, line in again.items())
    say(f"inputs that zlib's reading answers invalid while zlib asks for "
        f"more: "
        f"{len(early)}; continued in three ways each, zlib answers "
        f"{kinds['decoded']} decoded, {kinds['invalid']} invalid, "
        f"{kinds['incomplete']} incomplete, and {len(stops)} stop the "
        f"harness")
    for name, line in again.items():
        if dd.answer_of(line.split()[1], name).kind != "invalid":
            say(f"  {name}: {line.split()[1][:60]}")
    for message, times in collections.Counter(
            dd.answer_of(line.split()[1], name).why
            for name, line in again.items()).most_common():
        say(f"  {times:6} {message}")

    say(f"time: {round(time.time() - began)} seconds")
    (where / "report.txt").write_text("\n".join(report) + "\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except dd.Failed as e:
        print(f"explore: ERROR {e}")
        sys.exit(1)
