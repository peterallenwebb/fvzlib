#!/usr/bin/env python3
"""Make wrong versions of this spike's files, and check that each fails.

A wrong version is one change to one file.  It is made in a directory of
its own under wrong/, beside copies of the other files as they were
built.  A proof has to fail, inside the proof named here and with the
error named here.  So a version that fails for another reason, such as a
change that does not parse, is not counted as refused.

There are two kinds.

- **A client that expects something that is not so,** from
  cversions.py.  The change is to the client's C.  The C is translated
  again, the file about the program has to compile, and the proof of
  main has to fail: main can no longer be shown to return 0.  run.py
  runs the same changed clients against zlib.
- **A statement in Rocq made wrong:** what main is said to return, or
  what the model is said to answer.

A version that takes longer than LIMIT seconds is not counted as
refused, and neither is one whose other files take longer than that.

The script's working is that of spikes/tableproven's, but for the first
kind.

Usage: wrong.py --flags "ROCQ FLAGS" --clightgen "COMMAND" [--jobs N]
                [--only NAME]
       Run in the spike's directory, after its files are built.  COMMAND
       is clightgen with its options, as run two directories further
       down; the C file and -o are added to it.
"""
import argparse
import concurrent.futures
import pathlib
import re
import shlex
import shutil
import subprocess
import sys

from cversions import C_VERSIONS

# No version may take longer than this to fail, in seconds.
LIMIT = 1500

# What the proof of main says when a check cannot be shown to pass.
REFUSED = {
    'one-expects-a-refusal':
        'No applicable tactic',
    'one-expects-the-root-it-asked-for':
        'No applicable tactic',
    'one-expects-the-pointer-an-entry-further':
        'No matching clauses for match',
    'one-expects-another-value-in-the-second-entry':
        'No applicable tactic',
    'two-expects-the-second-table-an-entry-later':
        'No matching clauses for match',
    'two-expects-the-link-to-lead-an-entry-early':
        'No applicable tactic',
    'two-expects-another-symbol-through-the-link':
        'No applicable tactic',
    'two-expects-the-distance-root-it-asked-for':
        'No applicable tactic',
    'two-reads-past-the-array':
        'No matching clauses for match',
}
MAIN = {'readone': ('OneProgram', 'OneMain'),
        'readtwo': ('TwoProgram', 'TwoMain')}

# name: (file changed, text before, text after, the proof it must fail
# in, a part of the error it must give).
VERSIONS = {
    'one-main-said-to-return-1': (
        'OneMain',
        '    PROP () RETURN (Vint (Int.repr 0)) SEP (TT).',
        '    PROP () RETURN (Vint (Int.repr 1)) SEP (TT).',
        'body_main', 'Attempt to save an incomplete proof'),
    'one-the-model-said-to-give-a-root-of-2': (
        'OneMain',
        '  = Table.Built [Some (16, 1, 1); Some (16, 1, 2)] 1.',
        '  = Table.Built [Some (16, 1, 1); Some (16, 1, 2)] 2.',
        'the_table', 'Unable to unify'),
    'two-main-said-to-return-1': (
        'TwoMain',
        '    PROP () RETURN (Vint (Int.repr 0)) SEP (TT).',
        '    PROP () RETURN (Vint (Int.repr 1)) SEP (TT).',
        'body_main', 'Attempt to save an incomplete proof'),
    'two-the-link-said-to-lead-to-another-symbol': (
        'TwoMain',
        '    Znth 512 (snd tl) = entry_val (0, 1, 9) /\\\n',
        '    Znth 512 (snd tl) = entry_val (0, 1, 10) /\\\n',
        'first_table', 'Attempt to save an incomplete proof'),
    'two-the-first-table-said-to-have-515-entries': (
        'TwoMain',
        '    length (fst tl) = 514%nat /\\\n',
        '    length (fst tl) = 515%nat /\\\n',
        'first_table', 'Attempt to save an incomplete proof'),
    'two-the-second-call-given-one-entry-too-many': (
        'TwoMain',
        ('offset_val 2056 v_table, Tsh, 930, Zrepeat undef_entry 930,', 1),
        'offset_val 2056 v_table, Tsh, 931, Zrepeat undef_entry 931,',
        'body_main', 'cannot be unfocused this way'),
}

PROOF = re.compile(r"^\s*(?:Lemma|Theorem|Corollary|Example|Definition|Fixpoint)\s+"
                   r"([\w']+)")
AT = re.compile(r'File "\./(\w+)\.v", line (\d+)')


def deeper(flags):
    """The flags, for a directory two levels further down."""
    out = []
    for f in flags:
        out.append("../../" + f if f.startswith("../") else f)
    return out


def compiles(where, unit, flags):
    """Compile a file that has to compile.  Returns an error, or None."""
    try:
        done = subprocess.run(["rocq", "compile"] + deeper(flags)
                              + [unit + ".v"], cwd=where,
                              capture_output=True, text=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        return (f"{unit}.v, which has to compile, did not within {LIMIT} "
                "seconds")
    if done.returncode != 0:
        tail = " / ".join((done.stdout + done.stderr).strip()
                          .splitlines()[-3:])
        return f"{unit}.v itself does not compile: {tail}"
    return None


def fails_in(where, name, fails, proof, expect, flags):
    """The file has to fail, in the proof and with the error named."""
    text = (where / (fails + ".v")).read_text()
    try:
        done = subprocess.run(["rocq", "compile"] + deeper(flags)
                              + [fails + ".v"], cwd=where,
                              capture_output=True, text=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        return (f"wrong: ERROR {name}: {fails}.v did not fail within "
                f"{LIMIT} seconds")
    out = done.stdout + done.stderr
    if done.returncode == 0:
        return f"wrong: ERROR {name}: {fails}.v compiled"
    at = AT.findall(out)
    inside = "nowhere"
    if at and at[-1][0] == fails:
        for line in text.splitlines()[:int(at[-1][1])]:
            m = PROOF.match(line)
            if m:
                inside = m.group(1)
    if inside != proof or expect not in out:
        tail = " / ".join(out.strip().splitlines()[-3:])
        return (f"wrong: ERROR {name}: {fails}.v failed otherwise than "
                f"expected, in `{inside}`: {tail}")
    shutil.rmtree(where)
    return f"wrong: {name} fails in {fails}.v in `{proof}`, as it should"


def copy_to(name):
    here = pathlib.Path(".")
    where = here / "wrong" / name
    if where.exists():
        shutil.rmtree(where)
    where.mkdir(parents=True)
    for path in (list(here.glob("*.v")) + list(here.glob("*.vo"))
                 + list(here.glob("*.c"))):
        if not path.name.endswith("Audit.v"):
            shutil.copy(path, where / path.name)
    return where


def change(path, before, after, name):
    times = 1
    if isinstance(before, tuple):
        before, times = before
    text = path.read_text()
    if text.count(before) != times:
        return (f"wrong: ERROR {name}: the text to change is not found "
                f"{'once' if times == 1 else str(times) + ' times'}")
    path.write_text(text.replace(before, after))
    return None


def one_c(name, version, flags, clightgen):
    client, before, after, _ = version
    program, main = MAIN[client]
    where = copy_to(name)
    error = change(where / f"{client}.c", before, after, name)
    if error:
        return error
    made = subprocess.run(clightgen + [f"{client}.c", "-o",
                                       f"{client}_clight.v"], cwd=where,
                          capture_output=True, text=True)
    if made.returncode != 0:
        return (f"wrong: ERROR {name}: {client}.c is not translated: "
                + made.stderr.strip()[-300:])
    for unit in (f"{client}_clight", program):
        error = compiles(where, unit, flags)
        if error:
            return f"wrong: ERROR {name}: {error}"
    return fails_in(where, name, main, 'body_main', REFUSED[name], flags)


def one_v(name, version, flags):
    changed, before, after, proof, expect = version
    where = copy_to(name)
    error = change(where / (changed + ".v"), before, after, name)
    if error:
        return error
    return fails_in(where, name, changed, proof, expect, flags)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--flags", default="")
    parser.add_argument("--clightgen", required=True)
    parser.add_argument("--only", help="one version, by name")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    flags = shlex.split(args.flags)
    clightgen = shlex.split(args.clightgen)
    if set(REFUSED) != set(C_VERSIONS):
        print("wrong: ERROR REFUSED does not name the versions of "
              "cversions.py")
        return 1
    jobs = [(n, lambda n=n, v=v: one_c(n, v, flags, clightgen))
            for n, v in C_VERSIONS.items()]
    jobs += [(n, lambda n=n, v=v: one_v(n, v, flags))
             for n, v in VERSIONS.items()]
    if args.only:
        jobs = [j for j in jobs if j[0] == args.only]
        if not jobs:
            print(f"wrong: ERROR no version `{args.only}`")
            return 1
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        lines = list(pool.map(lambda job: job[1](), jobs))
    for line in lines:
        print(line, flush=True)
    bad = [line for line in lines if "ERROR" in line]
    if not bad:
        print(f"wrong: all {len(lines)} wrong versions fail, as they should")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
