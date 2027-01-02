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
    a lemma of one name need two printed names;
  * the file holds nothing but `Require` and `Print Assumptions`, and no
    `Require Import`.  So a printed name is the name of a result of a file
    of that name, and nothing the audit file defines or opens can stand in
    its place;
  * no result is printed twice;
  * the directory holds no other file named *Audit.v.  A file that is not
    compiled checks nothing, and is not to be taken for one that does.

With --complete the directory may hold a second file, ExecutionAudit.v.
Both are compiled, in one run.  AxiomAudit.v is held to the six alone.
ExecutionAudit.v is for results about executions: its results may also
use the five of audit/execution-axioms.txt, and none of them may be the
proof of a contract.  No result may be printed in both.  And every lemma,
theorem and example of the directory has to be printed in one of the two,
as FILE.NAME exactly.  For that

  * no file of the directory may open a module of its own, since the name
    of a result inside one cannot be told from the text;
  * no file of the directory may have the name of a file of another
    directory that is loaded under the same logical name.

Files that clightgen makes, named *_clight.v, are not looked at.

What is proven is found in the text of the files, with comments and
strings taken out: a name after Lemma, Theorem, Example, Corollary, Fact,
Remark or Proposition, wherever on a line it stands, and whether or not
Local, Global, Program or an attribute comes first.  A proof that ends a
Definition or an Instance is not found this way.  Where one matters it is
printed by hand.

An admitted lemma shows up as an axiom, so this also checks that nothing a
printed result depends on was admitted.

Usage: tools/check_axioms.py [--flags "ROCQ FLAGS"] [--also FILE] DIRECTORY
       tools/check_axioms.py [--flags "ROCQ FLAGS"] --complete DIRECTORY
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
FURTHER = ROOT / "audit" / "execution-axioms.txt"
AUDIT = "AxiomAudit.v"
EXECUTION = "ExecutionAudit.v"
CLOSED = "Closed under the global context"
REQUIRE = re.compile(r"(?:From [\w.']+ )?Require (?!Import\b|Export\b)"
                     r"[\w.' ]+")
PRINT = re.compile(r"Print Assumptions ([\w.']+)")
PROVEN = re.compile(r"(?<![\w'.])(?:Lemma|Theorem|Example|Corollary|Fact|"
                    r"Remark|Proposition)\s+([\w']+)")
MODULE = re.compile(r"(?<![\w'.])Module\s+(?!Type\b)"
                    r"(?:(?:Import|Export)\s+)?([\w']+)([^.]*)\.")
ENTRY = re.compile(r"^([\w.']+)\s*:(.*)$")


def squash(text):
    """One axiom as `name : statement`, with all white space made single."""
    return " ".join(text.split())


def code(text):
    """The text of a Rocq file with comments taken out and strings emptied.

    Comments nest, and a string inside a comment is read as a string, as
    Rocq reads it.  Line ends are kept.  A space stands where a comment
    began, because Rocq reads `Lemma(* c *)name` as two words.
    """
    out, depth, i, n = [], 0, 0, len(text)
    while i < n:
        two = text[i:i + 2]
        if two == "(*":
            if depth == 0:
                out.append(" ")  # a comment alone can part two words
            depth += 1
            i += 2
        elif two == "*)" and depth:
            depth -= 1
            i += 2
        elif text[i] == '"':
            j = text.find('"', i + 1)
            if depth == 0:
                out.append('""')
            i = n if j < 0 else j + 1
        else:
            if depth == 0 or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)


def proven(path):
    """The names of the results a file proves, as its text gives them."""
    return PROVEN.findall(code(path.read_text()))


def sentences(path):
    """What an audit file prints, in order, and what else is wrong in it."""
    printed, errors = [], []
    for sentence in re.split(r"\.(?:\s+|$)", code(path.read_text())):
        sentence = " ".join(sentence.split())
        found = PRINT.fullmatch(sentence)
        if found:
            printed.append(found.group(1))
        elif sentence and not REQUIRE.fullmatch(sentence):
            errors.append(f"{path.name} holds a sentence that is neither a "
                          f"Require nor a Print Assumptions: {sentence[:80]}")
    return printed, errors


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
    lemma is looked for as M.lemma, for a module M that is made from F.v.
    The lemma of M.v is itself looked for as M.lemma, as any other.
    """
    names = set(printed)
    missing = []
    for path in sorted(here.glob("*.v")):
        if path.name in audits:
            continue
        for lemma in proven(path):
            if not lemma.startswith("body_"):
                continue
            full = f"{path.stem}.{lemma}"
            if any(n == full or n.endswith("." + full) for n in names):
                continue
            made = [n for n in names if n.rsplit(".", 1)[-1] == lemma
                    and made_from(here, n, path)]
            if not made:
                missing.append((path, lemma))
    return missing


def made_from(here, printed_name, script):
    """Whether the module of a printed name is made from a script.

    That is how spikes/onescript/form.py makes a module: a file named
    made_*.v, whose first line says which script it is made from, and
    whose text ends with the whole text of that script.  A file that only
    mentions the script is not made from it.
    """
    parts = printed_name.split(".")
    if len(parts) < 2:
        return False
    module = here / (parts[-2] + ".v")
    if not (script.name.startswith("script_")
            and module.name.startswith("made_") and module.is_file()):
        return False
    text = module.read_text()
    first = text.partition("\n")[0]
    return (first.startswith("(* Made from ") and script.name in first
            and text.endswith(script.read_text()))


def scanned(here, audits):
    """The files of a directory whose every result has to be printed."""
    return [p for p in sorted(here.glob("*.v"))
            if p.name not in audits and not p.stem.endswith("_clight")]


def unprinted(here, printed, audits):
    """The results of a directory that neither audit file prints."""
    names = set(printed)
    return [(path, lemma) for path in scanned(here, audits)
            for lemma in proven(path)
            if f"{path.stem}.{lemma}" not in names]


def opened(here, audits):
    """The modules that the files of a directory open for themselves."""
    found = []
    for path in scanned(here, audits):
        for name, rest in MODULE.findall(code(path.read_text())):
            if ":=" not in rest:
                found.append((path, name))
    return found


def shadowed(here, flags, audits):
    """Files with the name of a file loaded under the same logical name."""
    words = shlex.split(flags)
    loaded = [(pathlib.Path(here, words[i + 1]).resolve(), words[i + 2])
              for i, w in enumerate(words[:-2]) if w in ("-Q", "-R")]
    mine = {logical for where, logical in loaded if where == here}
    found = []
    for where, logical in loaded:
        if where == here or logical not in mine:
            continue
        for path in scanned(here, audits):
            if (where / path.name).exists():
                found.append((path, where))
    return found


def named(path):
    """A path as it is written in a message."""
    path = path.resolve()
    return str(path.relative_to(ROOT) if ROOT in path.parents else path)


def check_file(here, label, flags, audit_name, also):
    """Compile one audit file and hold its results to the lists.

    Returns (what it prints, the line that reports it, errors).  The line
    is None where the file could not be compiled.
    """
    audit = here / audit_name
    printed, errors = sentences(audit)
    if not printed:
        errors.append(f"{audit_name} prints nothing")
    for name in sorted({n for n in printed if printed.count(n) > 1}):
        errors.append(f"{audit_name} prints {name} more than once")

    with tempfile.TemporaryDirectory() as tmp:
        out = (pathlib.Path(tmp) / audit_name).with_suffix(".vo")
        run = subprocess.run(["rocq", "compile", *shlex.split(flags),
                              "-o", str(out), audit_name],
                             cwd=here, capture_output=True, text=True)
    if run.returncode != 0:
        return printed, None, ([f"{audit_name} does not compile"]
                               + (run.stdout + run.stderr).splitlines())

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
    line = (f"axioms: {label}: {len(found)} results, {closed} closed, "
            f"{len(found) - closed} resting on axioms; "
            f"{len(used & allowed)} of {len(allowed)} allowed axioms used"
            + (f", and {len(used & further)} of {len(further)} further ones"
               if further else "")
            + (f"; {naming} name a parameter of CompCert's semantics"
               if naming else ""))
    return printed, line, errors


def check(directory, flags="", also=(), complete=False):
    """Check the audit of a directory.  Returns (lines, status)."""
    here = directory.resolve()
    label = named(here)
    if not (here / AUDIT).exists():
        return [f"axioms: ERROR {label}: no {AUDIT}"], 1
    if complete and also:
        return [f"axioms: ERROR {label}: --complete takes no --also: "
                f"{AUDIT} is held to the six, and {EXECUTION} to the "
                f"five more"], 1

    files = [(AUDIT, list(also))]
    if complete and (here / EXECUTION).is_file():
        files.append((EXECUTION, [FURTHER]))
    audits = {name for name, _ in files}
    errors = [f"{path.name} is an audit file that this run does not "
              f"compile" for path in sorted(here.glob("*Audit.v"))
              if path.name not in audits]

    lines, printed = [], {}
    for name, lists in files:
        printed[name], line, wrong = check_file(
            here, label + ("" if name == AUDIT else f" ({name})"), flags,
            name, lists)
        if line is None:
            return ([f"axioms: ERROR {label}: {wrong[0]}"] + wrong[1:]), 1
        lines.append(line)
        errors += wrong

    for path, lemma in uncovered(here, printed[AUDIT], audits):
        errors.append(f"{path.name}: {lemma} is proven but {AUDIT} does not "
                      f"print the assumptions of {path.stem}.{lemma}")
    for name in printed.get(EXECUTION, []):
        if name in printed[AUDIT]:
            errors.append(f"both audit files print {name}")
        if name.rsplit(".", 1)[-1].startswith("body_"):
            errors.append(f"{name} is the proof of a contract, and is "
                          f"printed in {EXECUTION}: it belongs in {AUDIT}")
    if complete:
        everything = [n for names in printed.values() for n in names]
        for path, lemma in unprinted(here, everything, audits):
            errors.append(f"{path.name}: {lemma} is proven but no audit "
                          f"file prints the assumptions of "
                          f"{path.stem}.{lemma}")
        for path, name in opened(here, audits):
            errors.append(f"{path.name} opens the module {name}: the names "
                          f"of the results inside it cannot be told from "
                          f"the text")
        for path, where in shadowed(here, flags, audits):
            errors.append(f"{path.name} has the name of a file of "
                          f"{named(where)}, loaded under the same logical "
                          f"name")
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


def probe(name):
    """A file whose one lemma rests on a further axiom."""
    return PROBE.format(name=name)


def plain(name):
    """A file whose one lemma rests on nothing."""
    return PLAIN.format(name=name)


def self_test():
    """Refuse what should be refused, and take what should be taken.

    Each case is a small directory made for it.  The script is wrong if a
    case that should fail passes, or the other way about, or if a case
    fails without the words it should fail with.
    """
    made = "(* Made from script_probe.v. *)\n"
    script = plain("body_closed")
    both = {"Base": plain("body_ok"), "E": probe("exec_ok")}
    cases = [
        # What the case is, its files, what each audit file prints (or its
        # whole text), what is expected (None to pass), and the options.
        # A file named script_ is not compiled.
        ("a result on a further axiom, with the six alone",
         {"Probe": probe("probe")}, {AUDIT: ["Probe.probe"]},
         "Probe.probe depends on an axiom that is not in", {}),
        ("the same result, with the further list",
         {"Probe": probe("probe")}, {AUDIT: ["Probe.probe"]},
         None, {"also": [FURTHER]}),
        ("a contract on a further axiom, with the six alone",
         {"Probe": probe("body_probe")}, {AUDIT: ["Probe.body_probe"]},
         "Probe.body_probe depends on an axiom that is not in", {}),
        ("a contract on a further axiom, with the further list",
         {"Probe": probe("body_probe")}, {AUDIT: ["Probe.body_probe"]},
         "Probe.body_probe is the proof of a contract", {"also": [FURTHER]}),
        ("a contract whose keyword is followed at once by a comment",
         {"Base": plain("ok"), "A": probe("body_gap").replace(
             "Lemma ", "Lemma(* contract *)")}, {AUDIT: ["Base.ok"]},
         "body_gap is proven but", {}),
        ("a nested comment as the only space before a result not printed",
         {"Base": plain("ok"), "A": probe("gap").replace(
             "Lemma ", "Lemma(* a (* b *) c *)")}, {AUDIT: ["Base.ok"]},
         "A.v: gap is proven but", {"complete": True}),
        ("a contract that is not printed",
         {"Probe": probe("body_probe"), "Other": probe("other")},
         {AUDIT: ["Other.other"]},
         "body_probe is proven but", {"also": [FURTHER]}),
        ("two contracts of one name, one printed",
         {"Probe": probe("body_probe"), "Other": probe("body_probe")},
         {AUDIT: ["Other.body_probe"]},
         "Probe.v: body_probe is proven", {"also": [FURTHER]}),
        ("two contracts of one name, both printed",
         {"A": plain("body_same"), "B": plain("body_same")},
         {AUDIT: ["A.body_same", "B.body_same"]}, None, {}),
        ("a result printed twice",
         {"Probe": probe("probe")}, {AUDIT: ["Probe.probe", "Probe.probe"]},
         "prints Probe.probe more than once", {"also": [FURTHER]}),
        ("a result that is not printed, where only contracts have to be",
         {"Probe": probe("probe"), "Other": probe("other")},
         {AUDIT: ["Other.other"]}, None, {"also": [FURTHER]}),
        ("a result that is not printed, where every one has to be",
         {"Probe": probe("probe"), "Other": plain("other")},
         {AUDIT: ["Other.other"]},
         "Probe.v: probe is proven but no audit file prints",
         {"complete": True}),
        ("a script, and a module made from it that is printed",
         {"script_probe": script, "made_one": made + script},
         {AUDIT: ["made_one.body_closed"]}, None, {}),
        ("a script, and a module made from it that is not printed",
         {"script_probe": script, "made_one": made + script,
          "made_two": made + script},
         {AUDIT: ["made_one.body_closed"]},
         "made_two.v: body_closed is proven", {}),
        ("a script, and a printed module that does not name it",
         {"script_probe": script, "Other": script},
         {AUDIT: ["Other.body_closed"]},
         "script_probe.v: body_closed is proven", {}),
        ("a script, and a printed module that names it and is not made "
         "from it",
         {"script_probe": probe("body_same"),
          "made_one": made + plain("body_same")},
         {AUDIT: ["made_one.body_same"]},
         "script_probe.v: body_same is proven", {}),
        ("a contract, and a printed one of its name in a file that "
         "mentions its file",
         {"A": probe("body_same"),
          "B": "(* Compare A.v. *)\n" + plain("body_same")},
         {AUDIT: ["B.body_same"]}, "A.v: body_same is proven", {}),
        ("a result printed only in an audit file that is not compiled",
         {"Base": plain("body_ok"), "Extra": probe("claim")},
         {AUDIT: ["Base.body_ok"], "OldAudit.v": ["Extra.claim"]},
         "OldAudit.v is an audit file that this run does not compile",
         {"complete": True}),
        ("a second audit file, where only one is compiled",
         both, {AUDIT: ["Base.body_ok"], EXECUTION: ["E.exec_ok"]},
         "ExecutionAudit.v is an audit file that this run does not compile",
         {}),
        ("the two audit files, each with its own results",
         both, {AUDIT: ["Base.body_ok"], EXECUTION: ["E.exec_ok"]},
         None, {"complete": True}),
        ("a result on a further axiom in the first of the two files",
         both, {AUDIT: ["Base.body_ok", "E.exec_ok"]},
         "E.exec_ok depends on an axiom that is not in", {"complete": True}),
        ("a result printed in both audit files",
         {"Base": plain("body_ok"), "E": plain("safe")},
         {AUDIT: ["Base.body_ok", "E.safe"], EXECUTION: ["E.safe"]},
         "both audit files print E.safe", {"complete": True}),
        ("a contract on a further axiom in the second of the two files",
         {"Base": plain("body_ok"), "E": probe("body_probe")},
         {AUDIT: ["Base.body_ok"], EXECUTION: ["E.body_probe"]},
         "E.body_probe is the proof of a contract", {"complete": True}),
        ("a closed contract in the second of the two files",
         {"Base": plain("body_ok"), "E": plain("body_two")},
         {AUDIT: ["Base.body_ok"], EXECUTION: ["E.body_two"]},
         "it belongs in AxiomAudit.v", {"complete": True}),
        ("a local lemma that is not printed",
         {"Base": plain("body_ok"),
          "Extra": probe("claim").replace("Lemma ", "Local Lemma ")},
         {AUDIT: ["Base.body_ok"]},
         "Extra.v: claim is proven but no audit file prints",
         {"complete": True}),
        ("a lemma that does not start its line, and is not printed",
         {"Base": plain("body_ok").rstrip("\n") + " "
          + plain("hidden").replace("\n", " ") + "\n"},
         {AUDIT: ["Base.body_ok"]},
         "Base.v: hidden is proven but no audit file prints",
         {"complete": True}),
        ("a lemma whose only print is in a comment",
         {"Base": plain("body_ok"), "Extra": plain("claim")},
         {AUDIT: "Require Base Extra.\nPrint Assumptions Base.body_ok.\n"
                 "(* Print Assumptions Extra.claim. *)\n"},
         "Extra.v: claim is proven but no audit file prints",
         {"complete": True}),
        ("a lemma that is only in a comment, and is not printed",
         {"Base": plain("body_ok") + "(* " + plain("old") + " *)\n"},
         {AUDIT: ["Base.body_ok"]}, None, {"complete": True}),
        ("a module of a file's own, printed for a result outside it",
         {"A": probe("claim") + "Module Sub.\n" + plain("claim")
          + "End Sub.\n"},
         {AUDIT: ["A.Sub.claim"]}, "A.v opens the module Sub",
         {"complete": True}),
        ("a result outside a file's own module, printed for the one "
         "inside it",
         {"A": plain("claim") + "Module Sub.\n" + probe("claim")
          + "End Sub.\n"},
         {AUDIT: ["A.claim"]}, "A.v opens the module Sub",
         {"complete": True}),
        ("an audit file that opens what it requires",
         {"Probe": plain("body_ok")},
         {AUDIT: "Require Import Probe.\n"
                 "Print Assumptions Probe.body_ok.\n"},
         "holds a sentence that is neither", {}),
        ("an audit file that proves a lemma of its own",
         {"Probe": plain("body_ok")},
         {AUDIT: "Require Probe.\n" + plain("mine")
                 + "Print Assumptions Probe.body_ok.\n"},
         "holds a sentence that is neither", {}),
        ("every result asked for, and a further list given",
         {"Probe": plain("body_ok")}, {AUDIT: ["Probe.body_ok"]},
         "--complete takes no --also",
         {"complete": True, "also": [FURTHER]}),
    ]
    wrong = 0
    for what, files, audits, expected, options in cases:
        with tempfile.TemporaryDirectory() as tmp:
            here = pathlib.Path(tmp)
            compiled = []
            for stem, text in files.items():
                (here / f"{stem}.v").write_text(text)
                if stem.startswith("script_"):
                    continue
                compiled.append(stem)
                built = subprocess.run(["rocq", "compile", "-Q", ".", "",
                                        f"{stem}.v"], cwd=here,
                                       capture_output=True, text=True)
                if built.returncode != 0:
                    print(f"axioms: ERROR self-test: {what}: {stem}.v does "
                          f"not compile\n{built.stdout}{built.stderr}")
                    return 1
            for name, prints in audits.items():
                if not isinstance(prints, str):
                    prints = ("Require " + " ".join(compiled) + ".\n"
                              + "".join(f"Print Assumptions {n}.\n"
                                        for n in prints))
                (here / name).write_text(prints)
            lines, status = check(here, "-Q . \"\"", **options)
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
    ap.add_argument("--complete", action="store_true",
                    help="every result of the directory has to be printed, "
                         "in AxiomAudit.v or in ExecutionAudit.v")
    ap.add_argument("--self-test", action="store_true",
                    help="check that this script refuses what it should")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    if args.directory is None:
        ap.error("a directory is needed")
    lines, status = check(args.directory, args.flags, args.also,
                          args.complete)
    print("\n".join(lines))
    return status


if __name__ == "__main__":
    sys.exit(main())
