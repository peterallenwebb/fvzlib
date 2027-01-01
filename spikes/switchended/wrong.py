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

Three versions change the transformation, two the relation the proof
keeps between the two programs, two the theorems, one the count over
zlib, and two the small program.  A version that takes longer than LIMIT
seconds is not counted as refused.

The script's working is that of spikes/tableproven's.

Usage: wrong.py --flags "ROCQ FLAGS" [--jobs N] [--only NAME]
       Run in the spike's directory, after its files are built.
"""
import argparse
import concurrent.futures
import pathlib
import re
import shlex
import shutil
import subprocess
import sys

# No version may take longer than this to fail, in seconds.
LIMIT = 300

# name: (file changed, text before, text after, the proof it must fail
# in, a part of the error it must give), or with a sixth part, the file
# that proof is in.  The text before may be a pair: the text, and how
# many times it stands.
VERSIONS = {
    # ---- The transformation, made wrong, in EndSwitch.v.  Each stops
    # the first lemma of EndSwitchSound.v that says what the
    # transformation does to the cases.
    # Every case ended, so that none runs on into the next.
    'every-case-ended-with-a-break': (
        'EndSwitch',
        '      | LScons _ _ _ => LScons c (end_stmt s) (end_cases rest)\n',
        '      | LScons _ _ _ => LScons c (Ssequence (end_stmt s) Sbreak) '
        '(end_cases rest)\n',
        'end_cases_cons', 'Unable to unify', 'EndSwitchSound'),
    'the-last-case-ended-with-a-continue': (
        'EndSwitch',
        '                    else Ssequence (end_stmt s) Sbreak) LSnil\n',
        '                    else Ssequence (end_stmt s) Scontinue) LSnil\n',
        'end_cases_one', 'Unable to unify', 'EndSwitchSound'),
    # ---- The relation between the two programs, made wrong.
    # No step counted as one in which the program as written waits.
    'no-step-counted-as-a-wait': (
        'EndSwitchSound',
        '          | Ssequence (Ssequence _ Sbreak) Sskip => 1\n',
        '          | Ssequence (Ssequence _ Sbreak) Sskip => 0\n',
        'step_sim', 'Cannot find witness'),
    # The added break, not known to be inside a switch.
    'the-added-break-not-known-to-be-in-a-switch': (
        'EndSwitchSound',
        "    match_cont true (Kseq Sbreak (Kseq Sskip (Kswitch k')))\n"
        "               (Kseq Sskip (Kswitch k)).",
        "    match_cont true (Kseq Sbreak (Kseq Sskip k'))\n"
        "               (Kseq Sskip k).",
        'find_label_end', 'No such assumption'),
    # ---- The theorem, with its premise taken away: the changed program
    # not asked never to go wrong.
    'the-changed-program-not-asked-to-be-safe': (
        'EndSwitchSound',
        'Theorem switches_ended_behaviour which p :\n'
        '  never_goes_wrong (end_program which p) ->\n'
        '  forall beh,\n',
        'Theorem switches_ended_behaviour which p :\n'
        '  forall beh,\n',
        'switches_ended_behaviour',
        'The term "N" has type "program_behavior"'),
    # The same behaviours, with that premise taken away.
    'the-same-behaviours-without-the-premise': (
        'EndSwitchSound',
        'Theorem same_behaviours_if_ended_safe which p :\n'
        '  never_goes_wrong (end_program which p) ->\n'
        '  forall beh,\n',
        'Theorem same_behaviours_if_ended_safe which p :\n'
        '  forall beh,\n',
        'same_behaviours_if_ended_safe',
        'No product even after head-reduction'),
    # ---- The count, made wrong: a file with a `switch` said to have
    # none.
    'a-file-with-a-switch-said-to-have-none': (
        'InZlib',
        '    crc32_clight.prog; gzclose_clight.prog; gzwrite_clight.prog;\n',
        '    crc32_clight.prog; gzlib_clight.prog; gzwrite_clight.prog;\n',
        'in_the_other_files', 'Unable to unify'),
    # ---- What is said to leave, made wrong: an assignment to a
    # variable.  The proof of the theorem does not mind, since a case
    # that is given no `break` is as it was.  The small program does:
    # its last case is such an assignment, and gets no `break`.
    'an-assignment-said-to-leave': (
        'EndSwitch',
        '  | Sbreak | Scontinue | Sreturn _ | Sgoto _ => true\n',
        '  | Sbreak | Scontinue | Sreturn _ | Sgoto _ | Sset _ _ => true\n',
        'written_runs_off_the_end', 'Not a discriminable equality', 'Join',
        ('EndSwitchSound',)),
    # ---- The small program, in Join.v.
    # The function as written, given to VST: its last case runs off the
    # end of the switch.
    'the-function-as-written-given-to-vst': (
        'Join',
        'Lemma body_choose : semax_body Vprog Gprog f_choose_ended '
        'choose_spec.',
        'Lemma body_choose : semax_body Vprog Gprog f_choose choose_spec.',
        'body_choose', 'No matching clauses for match'),
    # A value that no case names, allowed in the contract.
    'a-value-that-no-case-names-allowed': (
        'Join',
        '    PROP (0 <= kind <= 2; writable_share sh)',
        '    PROP (0 <= kind <= 3; writable_share sh)',
        'body_choose', 'Cannot find witness'),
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


def one(name, version, flags):
    changed, before, after, proof, expect = version[:5]
    fails = version[5] if len(version) > 5 else changed
    between = version[6] if len(version) > 6 else ()
    times = 1
    if isinstance(before, tuple):
        before, times = before
    here = pathlib.Path(".")
    where = here / "wrong" / name
    if where.exists():
        shutil.rmtree(where)
    where.mkdir(parents=True)
    for path in list(here.glob("*.v")) + list(here.glob("*.vo")):
        if not path.name.endswith("Audit.v"):
            shutil.copy(path, where / path.name)
    text = (where / (changed + ".v")).read_text()
    if text.count(before) != times:
        return (f"wrong: ERROR {name}: the text to change is not found "
                f"{'once' if times == 1 else str(times) + ' times'}")
    text = text.replace(before, after)
    (where / (changed + ".v")).write_text(text)
    if fails != changed:
        for unit in (changed,) + tuple(between):
            try:
                done = subprocess.run(["rocq", "compile"] + deeper(flags)
                                      + [unit + ".v"], cwd=where,
                                      capture_output=True, text=True,
                                      timeout=LIMIT)
            except subprocess.TimeoutExpired:
                return (f"wrong: ERROR {name}: {unit}.v, which has to "
                        f"compile, did not within {LIMIT} seconds")
            if done.returncode != 0:
                tail = " / ".join((done.stdout + done.stderr).strip()
                                  .splitlines()[-3:])
                return (f"wrong: ERROR {name}: {unit}.v itself does not "
                        f"compile: {tail}")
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


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--flags", default="")
    parser.add_argument("--only", help="one version, by name")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    flags = shlex.split(args.flags)
    versions = VERSIONS
    if args.only:
        if args.only not in versions:
            print(f"wrong: ERROR no version `{args.only}`")
            return 1
        versions = {args.only: versions[args.only]}
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        lines = list(pool.map(lambda item: one(item[0], item[1], flags),
                              versions.items()))
    for line in lines:
        print(line, flush=True)
    bad = [line for line in lines if "ERROR" in line]
    if not bad:
        print(f"wrong: all {len(lines)} wrong versions fail, as they should")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
