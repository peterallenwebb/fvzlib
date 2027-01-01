#!/usr/bin/env python3
"""Check that the proofs in a directory rest on allowed axioms only.

The directory holds a file AxiomAudit.v that prints, with
`Print Assumptions`, what each proven result depends on.  This script
compiles that file and requires that

  * every result is either closed, or depends only on axioms listed in
    audit/allowed-axioms.txt, each with the same statement as listed.  A
    result may also name a parameter of CompCert's semantics listed in
    audit/semantics-parameters.txt.  Those are not assumptions, and that
    file says why;
  * with --also FILE, a result may depend on the axioms listed in FILE as
    well.  That is for results about executions, which rest on more than
    the six.  A result whose name starts with `body_`, which is how the
    proof of a C function's contract is named, may not: it must rest on
    the six whatever list is given;
  * every lemma in the directory whose name starts with `body_` is printed
    there, under the name of the file it is in.  Two files that each prove
    a lemma of one name need two printed names.

With --audit NAME the file compiled is NAME and not AxiomAudit.v.  That is
for a directory that holds contracts and results about executions both,
and keeps the second in a file of their own: AxiomAudit.v is then checked
against the six alone, and the other file with --also.  The lemmas named
`body_` have to be printed in AxiomAudit.v, so a run with --audit does not
look for them.

With --complete every lemma, theorem and example of the directory has to
be printed, in AxiomAudit.v or in another file of the directory whose name
ends in Audit.v, under the name of the file it is in.  Without it only the
lemmas named `body_` have to be.  Files that clightgen makes, named
*_clight.v, are not looked at.

An admitted lemma shows up as an axiom, so this also checks that nothing a
printed result depends on was admitted.

Usage: tools/check_axioms.py [--flags "ROCQ FLAGS"] [--also FILE]
                             [--audit NAME] [--complete] DIRECTORY
       (run after the directory's Rocq sources are built)
       tools/check_axioms.py --self-test
       (needs rocq: checks that this script refuses what it should)
"""
import argparse
import pathlib
import re
import shlex
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ALLOWED = ROOT / "audit" / "allowed-axioms.txt"
PARAMETERS = ROOT / "audit" / "semantics-parameters.txt"
AUDIT = "AxiomAudit.v"
CLOSED = "Closed under the global context"
PRINT = re.compile(r"^\s*Print Assumptions\s+([\w.']+?)\s*\.\s*$", re.M)
BODY = re.compile(r"^\s*(?:Lemma|Theorem)\s+(body_[\w']*)", re.M)
PROVEN = re.compile(r"^\s*(?:Lemma|Theorem|Example|Corollary|Fact|Remark|"
                    r"Proposition)\s+([\w']+)", re.M)
ENTRY = re.compile(r"^([\w.']+)\s*:(.*)$")


def squash(text):
    """One axiom as `name : statement`, with all white space made single."""
    return " ".join(text.split())


def entries_of(path):
    """The entries of a list: blank-line separated, # for comments."""
    entries, current = set(), []
    for line in path.read_text().splitlines() + [""]:
        if line.startswith("#"):
            continue
        if line.strip():
            current.append(line)
        elif current:
            entries.add(squash(" ".join(current)))
            current = []
    return entries


def results(output):
    """What each `Print Assumptions` printed, in order.

    Returns (list, errors).  Each item is a list of axioms, empty for a
    closed result.  A line that cannot be understood is an error.
    """
    found, errors, block, entry = [], [], None, None

    def close_entry():
        nonlocal entry
        if entry is not None:
            block.append(squash(entry))
            entry = None

    for line in output.splitlines():
        if line.strip() == CLOSED:
            close_entry()
            block = None
            found.append([])
        elif line.strip() == "Axioms:":
            close_entry()
            block = []
            found.append(block)
        elif block is None:
            continue
        elif line[:1].isspace() and entry is not None:
            entry += " " + line
        elif line.startswith('File "') or not line.strip():
            close_entry()
            block = None
        elif ENTRY.match(line):
            close_entry()
            entry = line
        else:
            close_entry()
            errors.append(f"cannot read this line of an axiom list: {line}")
    close_entry()
    return found, errors


def uncovered(here, printed, audits):
    """The lemmas named `body_` that no printed name stands for.

    A lemma of file F.v is looked for as F.lemma.  So a lemma of one file
    is not taken as printed because a lemma of the same name in another
    file is.

    The one exception is a file that is a script and no module of its own:
    other files are made from its text, and those are the modules.  Its
    lemma is looked for as M.lemma, for a module M whose file M.v names
    F.v.  The lemma of M.v is itself looked for as M.lemma, as any other.
    """
    names = set(printed)
    missing = []
    for path in sorted(here.glob("*.v")):
        if path.name in audits:
            continue
        for lemma in BODY.findall(path.read_text()):
            full = f"{path.stem}.{lemma}"
            if any(n == full or n.endswith("." + full) for n in names):
                continue
            made = [n for n in names if n.rsplit(".", 1)[-1] == lemma
                    and names_file(here, n, path.name)]
            if not made:
                missing.append((path, lemma))
    return missing


def names_file(here, printed_name, file_name):
    """Whether the file of a printed name's module names another file."""
    parts = printed_name.split(".")
    if len(parts) < 2:
        return False
    module = here / (parts[-2] + ".v")
    return module.exists() and file_name in module.read_text()


def unprinted(here, audits):
    """The results of a directory that none of its audit files prints."""
    printed = set()
    for name in audits:
        printed |= set(PRINT.findall((here / name).read_text()))
    missing = []
    for path in sorted(here.glob("*.v")):
        if path.name in audits or path.stem.endswith("_clight"):
            continue
        stem = path.stem
        for lemma in PROVEN.findall(path.read_text()):
            full = f"{stem}.{lemma}"
            if not any(n == full or n.endswith("." + full)
                       or (n.startswith(stem + ".")
                           and n.endswith("." + lemma)) for n in printed):
                missing.append((path, lemma))
    return missing


def check(directory, flags="", also=(), audit_name=AUDIT, complete=False):
    """Check one audit file of a directory.  Returns (lines, status)."""
    here = directory.resolve()
    label = str(here.relative_to(ROOT) if ROOT in here.parents else here)
    if audit_name != AUDIT:
        label += f" ({audit_name})"
    audit = here / audit_name
    errors = []
    if not audit.exists():
        return [f"axioms: ERROR {label}: no {audit_name}"], 1

    printed = PRINT.findall(audit.read_text())
    if not printed:
        errors.append(f"{audit_name} prints nothing")
    for name in sorted({n for n in printed if printed.count(n) > 1}):
        errors.append(f"{audit_name} prints {name} more than once")
    if audit_name == AUDIT:
        audits = {p.name for p in here.glob("*Audit.v")}
        for path, lemma in uncovered(here, printed, audits):
            errors.append(f"{path.name}: {lemma} is proven but {AUDIT} "
                          f"does not print the assumptions of "
                          f"{path.stem}.{lemma}")
        if complete:
            for path, lemma in unprinted(here, audits):
                errors.append(f"{path.name}: {lemma} is proven but no "
                              f"audit file prints the assumptions of "
                              f"{path.stem}.{lemma}")

    with tempfile.TemporaryDirectory() as tmp:
        out = (pathlib.Path(tmp) / audit_name).with_suffix(".vo")
        run = subprocess.run(["rocq", "compile", *shlex.split(flags),
                              "-o", str(out), audit_name],
                             cwd=here, capture_output=True, text=True)
    if run.returncode != 0:
        return ([f"axioms: ERROR {label}: {audit_name} does not compile"]
                + (run.stdout + run.stderr).splitlines()), 1

    found, unread = results(run.stdout)
    errors += unread
    if len(found) != len(printed):
        errors.append(f"{len(printed)} results are printed in {audit_name} "
                      f"but {len(found)} answers came back")
    allowed = entries_of(ALLOWED)
    parameters = entries_of(PARAMETERS)
    further = set()
    for path in also:
        further |= entries_of(path.resolve())

    def named(path):
        path = path.resolve()
        return str(path.relative_to(ROOT) if ROOT in path.parents else path)

    lists = " or ".join(named(q) for q in [ALLOWED, *also])
    used = set()
    for name, axioms in zip(printed, found):
        contract = name.rsplit(".", 1)[-1].startswith("body_")
        for axiom in axioms:
            used.add(axiom)
            if axiom in allowed or axiom in parameters:
                continue
            if axiom not in further:
                errors.append(f"{name} depends on an axiom that is not in "
                              f"{lists}:\n    {axiom}")
            elif contract:
                errors.append(f"{name} is the proof of a contract, and "
                              f"depends on an axiom that is not in "
                              f"{named(ALLOWED)}:\n    {axiom}")

    # A result that only names parameters assumes nothing.
    closed = sum(1 for axioms in found if not set(axioms) - parameters)
    naming = sum(1 for axioms in found if set(axioms) & parameters)
    lines = [f"axioms: {label}: {len(found)} results, {closed} closed, "
             f"{len(found) - closed} resting on axioms; "
             f"{len(used & allowed)} of {len(allowed)} allowed axioms used"
             + (f", and {len(used & further)} of {len(further)} further ones"
                if further else "")
             + (f"; {naming} name a parameter of CompCert's semantics"
                if naming else "")]
    lines += [f"axioms: ERROR {label}: {e}" for e in errors]
    return lines, (1 if errors else 0)


# A lemma that rests on an axiom of audit/execution-axioms.txt and on no
# other, under a name given when the file is written.
PROBE = """From Stdlib Require Eqdep.
Lemma {name} (A : Type) (x : A) (P : A -> Type) (p : P x) (h : x = x) :
  p = eq_rect x P p x h.
Proof. exact (@Eqdep.Eq_rect_eq.eq_rect_eq A x P p h). Qed.
"""
# A lemma that rests on nothing.
PLAIN = """Lemma {name} : True.
Proof. exact I. Qed.
"""


def self_test():
    """Refuse what should be refused, and take what should be taken.

    Each case is a small directory made for it.  The script is wrong if a
    case that should fail passes, or the other way about, or if a case
    fails without the words it should fail with.
    """
    further = ROOT / "audit" / "execution-axioms.txt"
    cases = [
        # name, files, what AxiomAudit.v prints, --also, what is expected,
        # and for two of them, that every result is asked to be printed.
        # A lemma whose name ends in `closed` rests on nothing, and any
        # other on a further axiom.  A file named script_ is not compiled,
        # and one named made_ says it is made from script_probe.v.
        ("a result on a further axiom, with the six alone",
         {"Probe": "probe"}, ["Probe.probe"], [],
         "Probe.probe depends on an axiom that is not in"),
        ("the same result, with the further list",
         {"Probe": "probe"}, ["Probe.probe"], [further], None),
        ("a contract on a further axiom, with the six alone",
         {"Probe": "body_probe"}, ["Probe.body_probe"], [],
         "Probe.body_probe depends on an axiom that is not in"),
        ("a contract on a further axiom, with the further list",
         {"Probe": "body_probe"}, ["Probe.body_probe"], [further],
         "Probe.body_probe is the proof of a contract"),
        ("a contract that is not printed",
         {"Probe": "body_probe", "Other": "other"}, ["Other.other"],
         [further], "body_probe is proven but"),
        ("two contracts of one name, one printed",
         {"Probe": "body_probe", "Other": "body_probe"},
         ["Other.body_probe"], [further], "Probe.v: body_probe is proven"),
        ("a result printed twice",
         {"Probe": "probe"}, ["Probe.probe", "Probe.probe"], [further],
         "prints Probe.probe more than once"),
        ("a result that is not printed, where only contracts have to be",
         {"Probe": "probe", "Other": "other"}, ["Other.other"], [further],
         None),
        ("a result that is not printed, where every one has to be",
         {"Probe": "probe", "Other": "other"}, ["Other.other"], [further],
         "Probe.v: probe is proven but no audit file prints", True),
        ("a script, and a module made from it that is printed",
         {"script_probe": "body_closed", "made_one": "body_closed"},
         ["made_one.body_closed"], [], None),
        ("a script, and a module made from it that is not printed",
         {"script_probe": "body_closed", "made_one": "body_closed",
          "made_two": "body_closed"},
         ["made_one.body_closed"], [], "made_two.v: body_closed is proven"),
        ("a script, and a printed module that does not name it",
         {"script_probe": "body_closed", "Other": "body_closed"},
         ["Other.body_closed"], [],
         "script_probe.v: body_closed is proven"),
    ]
    wrong = 0
    for what, files, printed, also, expected, *rest in cases:
        with tempfile.TemporaryDirectory() as tmp:
            here = pathlib.Path(tmp)
            for stem, lemma in files.items():
                text = (PLAIN if lemma.endswith("closed") else PROBE)
                text = text.format(name=lemma)
                if stem.startswith("made_"):
                    text = "(* Made from script_probe.v. *)\n" + text
                (here / f"{stem}.v").write_text(text)
                if stem.startswith("script_"):
                    continue
                built = subprocess.run(["rocq", "compile", "-Q", ".", "",
                                        f"{stem}.v"], cwd=here,
                                       capture_output=True, text=True)
                if built.returncode != 0:
                    print(f"axioms: ERROR self-test: {stem}.v does not "
                          f"compile\n{built.stdout}{built.stderr}")
                    return 1
            (here / AUDIT).write_text(
                "Require "
                + " ".join(f for f in files if not f.startswith("script_"))
                + ".\n"
                + "".join(f"Print Assumptions {n}.\n" for n in printed))
            lines, status = check(here, "-Q . \"\"", also,
                                  complete=bool(rest))
        text = "\n".join(lines)
        if expected is None:
            ok = status == 0
        else:
            ok = status != 0 and expected in text
        if not ok:
            wrong += 1
            print(f"axioms: ERROR self-test: {what}: "
                  + ("passed" if status == 0 else "failed otherwise")
                  + f"\n{text}")
    print(f"axioms: self-test: {len(cases) - wrong} of {len(cases)} cases "
          f"as they should be")
    return 1 if wrong else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("directory", type=pathlib.Path, nargs="?")
    ap.add_argument("--flags", default="",
                    help="the flags the directory's files are compiled with")
    ap.add_argument("--also", type=pathlib.Path, action="append", default=[],
                    help="a further list of axioms these results may use")
    ap.add_argument("--audit", default=AUDIT,
                    help="the file that prints the assumptions")
    ap.add_argument("--complete", action="store_true",
                    help="every result of the directory has to be printed")
    ap.add_argument("--self-test", action="store_true",
                    help="check that this script refuses what it should")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    if args.directory is None:
        ap.error("a directory is needed")
    lines, status = check(args.directory, args.flags, args.also, args.audit,
                          args.complete)
    print("\n".join(lines))
    return status


if __name__ == "__main__":
    sys.exit(main())
