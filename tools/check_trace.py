#!/usr/bin/env python3
"""Check the traceability files in trace/.

For every file trace/*.toml this checks that:

  * each source document has the recorded SHA-256;
  * each passage occurs exactly once in its source, between its recorded
    `before` and `after` text, and equals its sentences joined in order;
  * each sentence has the recorded SHA-256 and a known status;
  * each name in `covered_by` is defined in the Rocq sources.  A name may
    be in a specification layer, `fvzlib.format.` or `fvzlib.api.`, or in
    a directory of C proofs, `fvzlib.proofs.<directory>.`;
  * `definition`, `theorem`, and `test` entries name at least one item, and
    `pending` and `not-covered` entries give a reason;
  * each `pending` entry names, in `waits_for`, a piece of work listed in
    trace/waits.toml, and that work is not closed.  No other entry has
    `waits_for`.  So a sentence cannot be left waiting for a milestone
    that has closed, and the count of entries that wait for each piece of
    work is printed;
  * an entry that names an item in the C proofs has a note.  Such an item
    holds for the configuration the proofs are about, not for every one,
    and rests on axioms where the specification layers rest on none.  The
    note is where the entry says what that leaves out.

This reads source text only, so it runs before the proofs are built.

In each run the rule about `waits_for` is given entries that break it,
and must refuse each.

Sources that live in the upstream zlib tree are read from the directory
given by --upstream.  Without it those passages are skipped and reported.
With --strict a skipped passage is an error.

Usage: tools/check_trace.py [--upstream DIR] [--strict]
"""
import argparse
import hashlib
import pathlib
import re
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent
STATUSES = {"definition", "theorem", "test", "pending", "not-covered"}
NEEDS_ITEMS = {"definition", "theorem", "test"}
NEEDS_NOTE = {"pending", "not-covered"}
WAITS = ROOT / "trace" / "waits.toml"
STATES = {"later", "open", "closed"}
DEFINING = r"(?:Definition|Fixpoint|Theorem|Lemma|Example|Inductive|Record)"


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def normalize(raw, strip):
    """Drop lines matching a strip pattern, then collapse white space."""
    kept = []
    for line in raw.splitlines():
        if any(re.match(p, line) for p in strip):
            continue
        kept.append(line.replace("\f", " "))
    return " ".join(" ".join(kept).split())


PROOFS = "fvzlib.proofs."


def logical_roots():
    """Map Rocq logical prefixes to directories: the specification layers,
    from _CoqProject, and each directory of C proofs, which its Makefile
    names fvzlib.proofs.<directory>."""
    roots = {}
    for line in (ROOT / "_CoqProject").read_text().splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[0] == "-Q":
            roots[parts[2]] = ROOT / parts[1]
    for directory in sorted((ROOT / "proofs").iterdir()):
        makefile = directory / "Makefile"
        if makefile.exists() and PROOFS + directory.name in makefile.read_text():
            roots[PROOFS + directory.name] = directory
    return roots


def resolve(name, roots):
    """Return an error string, or None if `name` is defined in the sources."""
    for prefix, directory in sorted(roots.items(), key=lambda kv: -len(kv[0])):
        if name.startswith(prefix + "."):
            rest = name[len(prefix) + 1:].split(".")
            if len(rest) != 2:
                return f"{name}: expected {prefix}.<File>.<name>"
            path = directory / (rest[0] + ".v")
            if not path.exists():
                return f"{name}: no file {path.relative_to(ROOT)}"
            pattern = rf"^\s*{DEFINING}\s+{re.escape(rest[1])}\b"
            if not re.search(pattern, path.read_text(), re.M):
                return f"{name}: not defined in {path.relative_to(ROOT)}"
            return None
    return f"{name}: no logical root matches"


def works_listed(text):
    """The pieces of work a pending entry may wait for: name -> state,
    and the errors in the list itself."""
    works, errors = {}, []
    for work in tomllib.loads(text).get("work", []):
        name, state = work.get("name"), work.get("state")
        if not name or not work.get("what"):
            errors.append("a piece of work needs a name and what it is")
        elif name in works:
            errors.append(f"{name!r} is listed twice")
        elif state not in STATES:
            errors.append(f"{name!r}: unknown state {state!r}")
        else:
            works[name] = state
    return works, errors


def waiting(sentence, works):
    """Return an error string, or None if the entry's `waits_for` is as
    the rule asks."""
    status, waits = sentence.get("status"), sentence.get("waits_for")
    if status != "pending":
        if waits is not None:
            return f"status {status} has waits_for, which is for pending"
        return None
    if waits is None:
        return "status pending needs waits_for"
    if waits not in works:
        return f"waits for {waits!r}, which trace/waits.toml does not list"
    if works[waits] == "closed":
        return f"waits for {waits!r}, which is closed"
    return None


def self_test():
    """Entries that break the rule about `waits_for` must be refused, and
    entries that keep it must not.  Return the number of ways tried."""
    works = {"done": "closed", "now": "open", "next": "later"}
    bad = [
        {"status": "pending"},
        {"status": "pending", "waits_for": "nothing listed"},
        {"status": "pending", "waits_for": "done"},
        {"status": "definition", "waits_for": "now"},
        {"status": "not-covered", "waits_for": "next"},
    ]
    good = [
        {"status": "pending", "waits_for": "now"},
        {"status": "pending", "waits_for": "next"},
        {"status": "theorem"},
    ]
    for entry in bad:
        if waiting(entry, works) is None:
            raise SystemExit(f"trace: ERROR self-test: {entry} is not refused")
    for entry in good:
        if waiting(entry, works) is not None:
            raise SystemExit(f"trace: ERROR self-test: {entry} is refused")
    listed = ('[[work]]\nname = "a"\nwhat = "x"\nstate = "open"\n',
              ['[[work]]\nname = "a"\nwhat = "x"\nstate = "done"\n',
               '[[work]]\nname = "a"\nstate = "open"\n',
               '[[work]]\nname = "a"\nwhat = "x"\nstate = "open"\n' * 2])
    if works_listed(listed[0])[1]:
        raise SystemExit("trace: ERROR self-test: a good list is refused")
    for text in listed[1]:
        if not works_listed(text)[1]:
            raise SystemExit("trace: ERROR self-test: a bad list is not refused")
    return len(bad) + len(listed[1])


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--upstream", help="directory holding the upstream zlib tree")
    ap.add_argument("--strict", action="store_true",
                    help="treat a skipped passage as an error")
    args = ap.parse_args()

    ways = self_test()
    roots = logical_roots()
    errors, skipped, counts, in_proofs = [], [], {}, 0
    files = sorted(f for f in (ROOT / "trace").glob("*.toml") if f != WAITS)
    if not files:
        errors.append("no files in trace/")
    works, problems = works_listed(WAITS.read_text()) if WAITS.exists() \
        else ({}, ["no such file"])
    errors += [f"{WAITS.relative_to(ROOT)}: {p}" for p in problems]
    waits = {name: 0 for name in works}

    for file in files:
        rel = file.relative_to(ROOT)
        doc = tomllib.loads(file.read_text())
        texts = {}
        for sid, src in doc.get("sources", {}).items():
            if "path" in src:
                path = ROOT / src["path"]
            elif args.upstream:
                path = pathlib.Path(args.upstream) / src["upstream_path"]
            else:
                texts[sid] = None
                continue
            if not path.exists():
                errors.append(f"{rel}: source {sid}: {path} not found")
                texts[sid] = None
                continue
            raw = path.read_bytes()
            if sha256_bytes(raw) != src["sha256"]:
                errors.append(f"{rel}: source {sid}: SHA-256 differs from the "
                              f"recorded one; the document has changed")
            texts[sid] = normalize(raw.decode("latin-1"), src.get("strip", []))

        for passage in doc.get("passage", []):
            pid = passage["id"]
            sentences = passage.get("sentence", [])
            if not sentences:
                errors.append(f"{rel}: {pid}: no sentences")
            for i, s in enumerate(sentences, 1):
                where = f"{rel}: {pid} sentence {i}"
                text = s["text"]
                if text != " ".join(text.split()):
                    errors.append(f"{where}: text is not white-space normalized")
                if sha256_bytes(text.encode()) != s.get("sha256"):
                    errors.append(f"{where}: sha256 does not match the text")
                status = s.get("status")
                if status not in STATUSES:
                    errors.append(f"{where}: unknown status {status!r}")
                    continue
                counts[status] = counts.get(status, 0) + 1
                items = s.get("covered_by", [])
                if status in NEEDS_ITEMS and not items:
                    errors.append(f"{where}: status {status} needs covered_by")
                if status in NEEDS_NOTE and not s.get("note"):
                    errors.append(f"{where}: status {status} needs a note")
                problem = waiting(s, works)
                if problem:
                    errors.append(f"{where}: {problem}")
                elif status == "pending":
                    waits[s["waits_for"]] += 1
                for name in items:
                    problem = resolve(name, roots)
                    if problem:
                        errors.append(f"{where}: {problem}")
                if any(name.startswith(PROOFS) for name in items):
                    in_proofs += 1
                    if not s.get("note"):
                        errors.append(f"{where}: names an item in the C "
                                      f"proofs, so it needs a note")

            source = texts.get(passage["source"], "missing")
            if source == "missing":
                errors.append(f"{rel}: {pid}: unknown source {passage['source']}")
                continue
            if source is None:
                skipped.append(f"{rel}: {pid}")
                continue
            body = " ".join(s["text"] for s in sentences)
            framed = " ".join(x for x in (passage["before"], body, passage["after"]) if x)
            if source.count(body) != 1:
                errors.append(f"{rel}: {pid}: passage occurs {source.count(body)} "
                              f"times in the source, expected exactly once")
            elif framed not in source:
                errors.append(f"{rel}: {pid}: passage is not directly between "
                              f"its `before` and `after` text")
            elif not passage["after"] and not source.endswith(body):
                errors.append(f"{rel}: {pid}: empty `after`, but the passage "
                              f"does not end the document")

    total = sum(counts.values())
    summary = ", ".join(f"{counts.get(s, 0)} {s}" for s in sorted(STATUSES))
    print(f"trace: {total} sentences in {len(files)} file(s): {summary}")
    if in_proofs:
        print(f"trace: {in_proofs} of them name an item in the C proofs")
    print("trace: pending entries wait for: " + "; ".join(
        f"{name} ({works[name]}), {waits[name]}" for name in works))
    print(f"trace: self-test: an entry or a list that breaks the rule about "
          f"waits_for is refused, in {ways} ways")
    for item in skipped:
        print(f"trace: SKIPPED {item} (needs --upstream)")
    for e in errors:
        print(f"trace: ERROR {e}")
    if errors or (skipped and args.strict):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
