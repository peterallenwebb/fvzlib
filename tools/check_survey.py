#!/usr/bin/env python3
"""Survey the rest of zlib with the verifier, and hold the table to it.

Proofs exist for one source file of zlib, adler32.c.  This looks at
every function of the other fourteen, as the default build compiles
them, and asks what a proof of each would meet.  It is question 2 of
Milestone 3.

audit/survey/table.toml is the table.  This fails unless the table says
exactly what is found here, function by function.  So a function cannot
be left out of the table, and nothing can be said of one there that
this does not test.

What it does, in build/survey:

  * translates the fifteen source files with clightgen, under the flags
    in proofs/zlib.mk;
  * gives each function of the fourteen a contract that says nothing,
    and tries VST's start on it.  A function starts, or it is refused
    for a reason.  The reason is taken from what VST says, and must be
    one this tool has a name for and can bear out by a count;
  * counts, in each function, what audit/survey/Counts.v counts: jumps,
    structure copies, members of unions, pointers compared for order
    and subtracted, pointers made into pointers to numbers of another
    size, pointers made into numbers, calls through a pointer, and the
    functions called from outside zlib.  For each member of a union it
    counts the reads and the writes;
  * compiles audit/survey/Semantics.v, which proves what CompCert's
    semantics gives for four of those operations, and checks the axioms
    it rests on;
  * translates audit/survey/probe.c and compiles audit/survey/Probe.v,
    which tries VST on the smallest example of each construct;
  * compiles audit/survey/Unions.v, which proves for zlib's own unions
    that a value written by one member may be read by the other;
  * reads the lines of zlib's source that the table quotes.

What it does not show.

  * VST's start is the start.  A function that starts may hold what no
    proof can pass.  The counts say where to look, and no more: a count
    of pointers compared says nothing of whether they point into one
    object.
  * Only what Counts.v counts is counted.  A construct no one thought
    of is not found.
  * A probe shows what VST does with one small function.  It does not
    show that no proof exists by another way.
  * One target and one configuration: x86-64 Linux, and the flags of
    proofs/zlib.mk.  Code the preprocessor leaves out is not seen.
  * Nothing is proven about any function of zlib here.

Run it inside the toolchain container.

Usage: tools/check_survey.py [--jobs N] [--write]

  --write   write the table from what is found, in place of checking it.
            The table is then to be read before it is committed.
"""
import argparse
import concurrent.futures
import copy
import pathlib
import re
import shlex
import shutil
import subprocess
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent
BUILD = ROOT / "build"
PATCHED = BUILD / "zlib-patched"
WORK = BUILD / "survey"
AUDIT = ROOT / "audit" / "survey"
TABLE = AUDIT / "table.toml"

# The counts of Counts.v that a row of the table gives when they are not
# zero, in the order of the record there.
COUNTS = ["jumps", "labels", "copies", "union_members",
          "pointers_ordered", "pointers_subtracted", "casts_to_wider",
          "casts_to_narrower", "pointers_to_numbers", "numbers_to_pointers",
          "pointer_calls", "builtins", "addressed_locals"]

# The reasons for which VST's start refuses a function: the name the
# table uses, the words of VST that give it, and the count that has to
# bear it out.
REASONS = [
    ("structure copy", "internal structure-copying",
     lambda row: row["copies"] > 0),
    ("variable arguments", "vararg function definitions are not supported",
     lambda row: row["variadic"]),
]


class Failure(Exception):
    pass


def settings():
    found = {}
    for line in (ROOT / "proofs" / "zlib.mk").read_text().splitlines():
        m = re.match(r"(\w+)\s*:=\s*(.*)", line)
        if m:
            found[m.group(1)] = m.group(2).strip()
    return found


def run(cmd, timeout=3600):
    try:
        done = subprocess.run(cmd, cwd=WORK, capture_output=True, text=True,
                              timeout=timeout)
    except subprocess.TimeoutExpired:
        raise Failure(f"{' '.join(cmd)} was stopped after {timeout} seconds")
    return done.returncode, done.stdout + done.stderr


def must(cmd, timeout=3600):
    code, out = run(cmd, timeout)
    if code != 0:
        raise Failure(f"{' '.join(cmd)} failed\n{out[-2000:]}")
    return out


def compile_each(names, jobs):
    """Compile NAME.v for each name, several at once.  Returns what each
    printed."""
    def one(name):
        return name, must(["rocq", "compile", "-Q", ".", "", name + ".v"])
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        return dict(pool.map(one, names))


# ---- reading a Clight file -------------------------------------------------

def split_top(text, sep):
    parts, depth, cur, i = [], 0, "", 0
    while i < len(text):
        c = text[i]
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
        if depth == 0 and text.startswith(sep, i):
            parts.append(cur)
            cur = ""
            i += len(sep)
            continue
        cur += c
        i += 1
    parts.append(cur)
    return [p.strip() for p in parts]


def params_of(text):
    """The types of the parameters, from the text of fn_params."""
    text = " ".join(text.split())
    if text.startswith("(") and text.endswith(")"):
        text = text[1:-1]
    types = []
    for element in split_top(text, "::"):
        if element in ("nil", ""):
            continue
        if not (element.startswith("(") and element.endswith(")")):
            raise Failure(f"a parameter is not read: {element}")
        types.append(",".join(split_top(element[1:-1], ",")[1:]).strip())
    return types


FUNCTION = re.compile(
    r"^Definition f_(\w+) := \{\|\s*fn_return := (.*?);\s*"
    r"fn_callconv := (.*?);\s*fn_params := (.*?);\s*fn_vars", re.S | re.M)


def functions_of(clight):
    """Each function of a Clight file: its name, the type it returns and
    the types of its parameters, in the order of the file."""
    found = [(m.group(1), " ".join(m.group(2).split()), params_of(m.group(4)))
             for m in FUNCTION.finditer(clight)]
    if len(found) != len(re.findall(r"^Definition f_\w+ :=", clight, re.M)):
        raise Failure("a function of a Clight file is not read")
    return found


UNION = re.compile(r"Composite \w+ Union\s*\((.*?)\)\s*noattr", re.S)


def union_members_of(clight):
    """The names of the members of the unions that a Clight file
    declares."""
    names = []
    for m in UNION.finditer(clight):
        for name in re.findall(r"Member_plain _(\w+)", m.group(1)):
            if name not in names:
                names.append(name)
    return names


# ---- what is given to Rocq -------------------------------------------------

def start_file(name, functions):
    """A Rocq file that gives each function a contract that says nothing
    and tries VST's start on it."""
    out = ["From Ltac2 Require Ltac2 Message Control.",
           "Require Import VST.floyd.proofauto.",
           f"Require Import {name}_clight.",
           "#[export] Instance CompSpecs : compspecs. make_compspecs prog. "
           "Defined.",
           "Definition Vprog : varspecs. mk_varspecs prog. Defined.", ""]
    for f, returns, types in functions:
        if types:
            withs = ", ".join(f"a{i} : val" for i in range(len(types)))
            values = "; ".join(f"a{i}" for i in range(len(types)))
        else:
            withs, values = "u : unit", ""
        post = ("PROP () RETURN () SEP ()" if returns == "tvoid"
                else "EX r : val, PROP () RETURN (r) SEP ()")
        out += [
            f"Definition {f}_spec : ident * funspec :=",
            f" DECLARE _{f}",
            f"  WITH {withs}",
            f"  PRE [ {', '.join(types)} ] PROP () PARAMS ({values}) SEP ()",
            f"  POST [ {returns} ] {post}.",
            f"Goal semax_body Vprog [] f_{f} {f}_spec.",
            "Proof.",
            "  ltac2:(Ltac2.Control.plus",
            "    (fun () => ltac1:(timeout 600 start_function);",
            "       Ltac2.Message.print",
            f'         (Ltac2.Message.of_string "survey: starts {f}"))',
            "    (fun e => Ltac2.Message.print (Ltac2.Message.concat",
            f'       (Ltac2.Message.of_string "survey: refused {f}: ")',
            "       (Ltac2.Message.of_exn e)))).",
            f'  idtac "survey: end {f}".',
            "Abort.", ""]
    return "\n".join(out)


def count_file(name, functions, members):
    """A Rocq file that prints the row of counts of each function, and
    for each member of a union the reads and the writes of it."""
    out = ["Require Import VST.floyd.proofauto.", "Require Import Counts.",
           f"Require Import {name}_clight.",
           "Set Printing Width 1000000.", "Set Printing Depth 1000000.", ""]
    for f, _, _ in functions:
        out += [f"Definition c_{f} := Eval vm_compute in "
                f"(survey global_definitions f_{f}).",
                f"Print c_{f}."]
        for m in members:
            out += [f"Definition u_{f}__{m} := Eval vm_compute in "
                    f"(member_row _{m} f_{f}).",
                    f"Print u_{f}__{m}."]
    return "\n".join(out) + "\n"


def starts_of(printed, functions):
    """What VST's start did with each function: None where it started,
    and what VST said where it did not."""
    said = {}
    for f, _, _ in functions:
        m = re.search(rf"^survey: (starts {f}$|refused {f}: (.*?))\n"
                      rf"survey: end {f}$", printed, re.S | re.M)
        if not m:
            raise Failure(f"nothing is printed of the start of {f}")
        said[f] = None if m.group(1).startswith("starts") else m.group(2)
    return said


def counts_of(printed, functions, members):
    rows = {}
    for f, _, _ in functions:
        m = re.search(rf"^c_{f} = \{{\|(.*?)\|\}}\s*: row", printed,
                      re.S | re.M)
        if not m:
            raise Failure(f"no row of counts is printed for {f}")
        body = " ".join(m.group(1).split())
        row = {}
        for key, value in re.findall(r"(\w+) := (\[.*?\]|[^;]+)(?:;|$)", body):
            row[key] = value.strip()
        outside = re.findall(r'\("([^"]+)"%string, (true|false)\)',
                             row.pop("calls_outside"))
        for key in list(row):
            row[key] = (row[key] == "true" if row[key] in ("true", "false")
                        else int(row[key]))
        row["outside"] = [(n, v == "true") for n, v in outside]
        row["reads"], row["writes"] = {}, {}
        for member in members:
            u = re.search(rf"^u_{f}__{member} = \((\d+), (\d+), (\d+)\)",
                          printed, re.M)
            if not u:
                raise Failure(f"nothing is printed of {member} in {f}")
            reads, writes, addressed = (int(x) for x in u.groups())
            if addressed:
                raise Failure(f"{f} takes the address of the member "
                              f"{member} of a union: what is read and "
                              "written through it is not counted")
            if reads:
                row["reads"][member] = reads
            if writes:
                row["writes"][member] = writes
        used = sum(row["reads"].values()) + sum(row["writes"].values())
        if used != row["union_members"]:
            raise Failure(f"{f}: {row['union_members']} places use a member "
                          f"of a union, and {used} are counted as a read "
                          "or a write")
        rows[f] = row
    return rows


# ---- the survey ------------------------------------------------------------

def survey(jobs):
    """Everything the table states, found afresh."""
    conf = settings()
    defines = shlex.split(conf["ZLIB_DEFINES"])
    verified = conf["ZLIB_VERIFIED"].split()
    sources = sorted(p.name for p in PATCHED.glob("*.c"))
    if not sources:
        raise Failure(f"no source file in {PATCHED.relative_to(ROOT)}: "
                      "run `make check` first")
    if WORK.exists():
        shutil.rmtree(WORK)
    WORK.mkdir(parents=True)

    # the fifteen files as the verifier reads them
    stems = [s[:-2] for s in sources]
    for stem in stems:
        must(["clightgen", "-normalize", "-I", str(PATCHED), *defines,
              str(PATCHED / (stem + ".c")), "-o", f"{stem}_clight.v"])
    compile_each([f"{s}_clight" for s in stems], jobs)
    functions = {s: functions_of((WORK / f"{s}_clight.v").read_text())
                 for s in stems}
    in_zlib = {f for s in stems for f, _, _ in functions[s]}
    surveyed = [s for s in stems if s + ".c" not in verified]

    # the counting functions, the facts and the probes
    for name in ("Counts.v", "Semantics.v", "AxiomAudit.v", "Probe.v",
                 "probe.c", "Unions.v"):
        shutil.copy(AUDIT / name, WORK / name)
    compile_each(["Counts", "Semantics", "Unions"], jobs)
    must(["clightgen", "-normalize", "probe.c", "-o", "probe_clight.v"])
    compile_each(["probe_clight"], 1)
    probes = re.findall(r"^probe: (.*)$",
                        compile_each(["Probe"], 1)["Probe"], re.M)
    code, axioms = run([sys.executable, str(ROOT / "tools" / "check_axioms.py"),
                        "--flags", '-Q . ""', "."])
    if code != 0:
        raise Failure("the facts of Semantics.v rest on an axiom that is "
                      f"not allowed\n{axioms[-2000:]}")
    axioms = [l for l in axioms.splitlines() if l.startswith("axioms:")]

    # VST's start and the counts, for every function of the fourteen
    members = {s: union_members_of((WORK / f"{s}_clight.v").read_text())
               for s in surveyed}
    for s in surveyed:
        (WORK / f"Start_{s}.v").write_text(start_file(s, functions[s]))
        (WORK / f"Count_{s}.v").write_text(
            count_file(s, functions[s], members[s]))
    printed = compile_each([f"{kind}_{s}" for s in surveyed
                            for kind in ("Start", "Count")], jobs)

    rows, outside = [], {}
    for s in surveyed:
        said = starts_of(printed[f"Start_{s}"], functions[s])
        counted = counts_of(printed[f"Count_{s}"], functions[s], members[s])
        for f, _, _ in functions[s]:
            c = counted[f]
            row = {"file": s + ".c", "name": f}
            if said[f] is None:
                row["start"] = "starts"
                for reason, _, borne_out in REASONS:
                    if borne_out(c):
                        raise Failure(
                            f"{f} starts, and a count says it would be "
                            f"refused for: {reason}")
            else:
                row["start"] = "refused"
                named = [r for r, words, _ in REASONS if words in said[f]]
                if len(named) != 1:
                    raise Failure(
                        f"VST refuses {f} for a reason this tool has no "
                        f"name for:\n{said[f]}")
                borne_out = [b for r, _, b in REASONS if r == named[0]][0]
                if not borne_out(c):
                    raise Failure(f"VST refuses {f} for: {named[0]}, and "
                                  "the count does not bear that out")
                row["reason"] = named[0]
            row["statements"] = c["statements"]
            row["loops"] = c["loops"]
            for key in COUNTS:
                if c[key]:
                    row[key] = c[key]
            if c["reads"]:
                row["union_reads"] = c["reads"]
            if c["writes"]:
                row["union_writes"] = c["writes"]
            called = sorted({n for n, _ in c["outside"] if n not in in_zlib})
            if called:
                row["calls_outside_zlib"] = called
            for n, variadic in c["outside"]:
                if n in in_zlib:
                    continue
                entry = outside.setdefault(
                    n, {"name": n, "calls": 0, "files": set(),
                        "variadic": variadic})
                entry["calls"] += 1
                entry["files"].add(s + ".c")
            rows.append(row)
    outside = [dict(e, files=sorted(e["files"]))
               for _, e in sorted(outside.items())]
    return {"probe": [{"says": p} for p in probes], "outside": outside,
            "function": rows}, axioms


def note_errors(notes):
    """A note quotes a line of zlib's source: the line has to say it."""
    errors = []
    for note in notes:
        path = PATCHED / note["file"]
        lines = path.read_text().splitlines() if path.exists() else []
        line = lines[note["line"] - 1] if 0 < note["line"] <= len(lines) else ""
        if note["words"] not in line:
            errors.append(f"{note['file']} line {note['line']} does not say: "
                          f"{note['words']}")
    return errors


def differences(table, found):
    """Every way in which the table is not what was found."""
    errors = []
    for kind, key in (("function", ("file", "name")), ("outside", ("name",)),
                      ("probe", ("says",))):
        stated = {tuple(e[k] for k in key): e for e in table.get(kind, [])}
        seen = {tuple(e[k] for k in key): e for e in found[kind]}
        if len(stated) != len(table.get(kind, [])):
            errors.append(f"the table has a {kind} twice")
        for k in seen:
            if k not in stated:
                errors.append(f"{kind} {' '.join(k)}: not in the table")
            elif stated[k] != seen[k]:
                for field in sorted(set(stated[k]) | set(seen[k])):
                    a, b = stated[k].get(field), seen[k].get(field)
                    if a != b:
                        errors.append(
                            f"{kind} {' '.join(k)}: {field} is "
                            f"{'not given' if a is None else a} in the "
                            f"table and {'nothing' if b is None else b} "
                            "as found")
        for k in stated:
            if k not in seen:
                errors.append(f"{kind} {' '.join(k)}: in the table and "
                              "not found")
    return errors


# ---- the table as text -----------------------------------------------------

HEADER = '''\
# What the verifier makes of the fourteen source files of zlib that have
# no proof.  Question 2 of Milestone 3.  audit/survey/README.md says what
# it means and what it does not show.
#
# tools/check_survey.py finds all of this afresh in every full build, and
# fails unless this file says exactly what it finds.  The entries for the
# probes, for what is called from outside zlib and for the functions are
# written by `tools/check_survey.py --write`.  The notes are written by
# hand.
#
# A function has
#   start       "starts": VST's start accepts it, with a contract that
#               says nothing.  "refused": it does not, and `reason` says
#               why
#   statements  the statements of the Clight that clightgen gives for it
#   loops       the loops among them
# and then each count of audit/survey/Counts.v that is not zero:
#   jumps, labels          a goto, and a label
#   copies                 a statement that copies a structure
#   union_members          a member of a union read or written
#   union_reads            of those, the reads, by the name of the member
#   union_writes           and the writes
#   pointers_ordered       two pointers compared by <, >, <= or >=
#   pointers_subtracted    one pointer subtracted from another
#   casts_to_wider         a pointer to numbers made into a pointer to
#                          wider numbers
#   casts_to_narrower      the same, to narrower numbers
#   pointers_to_numbers    a pointer made into a number
#   numbers_to_pointers    a number that is not a constant made into a
#                          pointer
#   pointer_calls          a call through a pointer to a function
#   builtins               a statement that is a compiler builtin
#   addressed_locals       local variables whose address is taken
#   calls_outside_zlib     the functions it calls that zlib does not
#                          define
'''


def toml_value(v):
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, str):
        return '"' + v.replace("\\", "\\\\").replace('"', '\\"') + '"'
    if isinstance(v, dict):
        return ("{ " + ", ".join(f"{k} = {toml_value(x)}"
                                 for k, x in v.items()) + " }")
    return "[" + ", ".join(toml_value(x) for x in v) + "]"


def table_text(found, notes):
    out = [HEADER]
    out.append("# ---- lines of zlib's source that bear on memory that is "
               "read before it\n# ---- is written.  No count finds this.\n")
    for note in notes:
        out.append("[[note]]")
        out += [f"{k} = {toml_value(note[k])}" for k in note]
        out.append("")
    out.append("# ---- what VST does with the smallest example of each "
               "construct:\n# ---- audit/survey/Probe.v\n")
    for kind, comment in (
            ("probe", None),
            ("outside", "# ---- the functions called that zlib does not "
                        "define\n"),
            ("function", "# ---- the functions of the fourteen files, in "
                         "the order of each file\n")):
        if comment:
            out.append(comment)
        for entry in found[kind]:
            out.append(f"[[{kind}]]")
            out += [f"{k} = {toml_value(v)}" for k, v in entry.items()]
            out.append("")
    return "\n".join(out)


# ---- what is said at the end -----------------------------------------------

def summary(found, axioms):
    rows = found["function"]
    files = sorted({r["file"] for r in rows})
    refused = [r for r in rows if r["start"] == "refused"]
    by_reason = {}
    for r in refused:
        by_reason.setdefault(r["reason"], []).append(r["name"])
    lines = [f"{len(rows)} functions of {len(files)} files: "
             f"{len(rows) - len(refused)} start, {len(refused)} are refused"]
    for reason, names in sorted(by_reason.items()):
        lines.append(f"  refused for: {reason}: {', '.join(names)}")
    for key in COUNTS:
        have = [r for r in rows if key in r]
        if have:
            total = sum(r[key] for r in have)
            lines.append(f"  {key}: {total} in {len(have)} functions")
    by_member = {}
    for r in rows:
        for kind in ("union_reads", "union_writes"):
            for member, n in r.get(kind, {}).items():
                pair = by_member.setdefault(member, [0, 0])
                pair[kind == "union_writes"] += n
    if by_member:
        lines.append("  members of unions: " + "; ".join(
            f"{m} {a} reads and {b} writes"
            for m, (a, b) in by_member.items()))
    lines.append(f"  {len(found['outside'])} functions are called that zlib "
                 "does not define, "
                 f"{sum(1 for e in found['outside'] if e['variadic'])} of "
                 "them with a variable number of arguments")
    lines.append(f"  {sum(r['statements'] for r in rows)} statements and "
                 f"{sum(r['loops'] for r in rows)} loops")
    lines += [f"  {p['says']}" for p in found["probe"]]
    lines += ["  " + a for a in axioms]
    return lines


def self_test(table, found):
    """Tables that the files do not bear out: each has to be refused."""
    def changed(change):
        t = copy.deepcopy(table)
        change(t)
        return t

    def first(t, start):
        return next(f for f in t["function"] if f["start"] == start)

    def with_count(t):
        return next(f for f in t["function"]
                    if any(k in f for k in COUNTS))

    def set_count(t):
        f = with_count(t)
        k = next(k for k in COUNTS if k in f)
        f[k] += 1

    def drop_count(t):
        f = with_count(t)
        del f[next(k for k in COUNTS if k in f)]

    def swap_union(t):
        f = next(f for f in t["function"] if "union_reads" in f)
        member = next(iter(f["union_reads"]))
        f["union_reads"][member] -= 1
        writes = f.setdefault("union_writes", {})
        writes[member] = writes.get(member, 0) + 1

    wrong = [
        ("a function left out", lambda t: t["function"].pop(0)),
        ("a function that is not there",
         lambda t: t["function"].append(dict(t["function"][0], name="none"))),
        ("a function that starts said to be refused",
         lambda t: first(t, "starts").update(start="refused",
                                             reason="structure copy")),
        ("a function that is refused said to start",
         lambda t: first(t, "refused").update(start="starts")),
        ("another reason",
         lambda t: first(t, "refused").update(reason="another")),
        ("a count that is one more", set_count),
        ("a count left out", drop_count),
        ("another number of statements",
         lambda t: t["function"][0].update(
             statements=t["function"][0]["statements"] + 1)),
        ("a read of a union said to be a write", swap_union),
        ("a called function left out", lambda t: t["outside"].pop(0)),
        ("another number of calls",
         lambda t: t["outside"][0].update(calls=t["outside"][0]["calls"] + 1)),
        ("a probe left out", lambda t: t["probe"].pop(0)),
        ("a probe that says something else",
         lambda t: t["probe"][0].update(says="something else")),
    ]
    passed = [name for name, change in wrong
              if not differences(changed(change), found)]
    note = copy.deepcopy(table["note"][0])
    note["words"] = "words that are not there"
    if not note_errors([note]):
        passed.append("a note that the source does not say")
    if passed:
        raise Failure("self-test: a wrong table is accepted: "
                      + "; ".join(passed))
    return len(wrong) + 1


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    try:
        table = tomllib.loads(TABLE.read_text()) if TABLE.exists() else {}
        notes = table.get("note", [])
        found, axioms = survey(args.jobs)
        errors = note_errors(notes)
        if not notes:
            errors.append("the table has no note")
        if args.write:
            TABLE.write_text(table_text(found, notes))
            print(f"survey: wrote {TABLE.relative_to(ROOT)}: read it before "
                  "it is committed")
        else:
            errors += differences(table, found)
        if errors:
            for e in errors:
                print(f"survey: ERROR {e}")
            return 1
        for line in summary(found, axioms):
            print(f"survey: {line}")
        if not args.write:
            ways = self_test(table, found)
            print("survey: self-test: a table that the files do not bear "
                  f"out is refused in each of {ways} ways")
        return 0
    except Failure as e:
        print(f"survey: ERROR {e}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
