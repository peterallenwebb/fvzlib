#!/usr/bin/env python3
"""Check the numbers that the documents state against a fresh count.

The README and the reviewers' guide state numbers: how many lines a
specification has, how many inputs the fixed set has, how many mutants
survive.  Each was written by hand, and nothing read it again.  A count
that changes then leaves the sentence as it was, and the build passes.

audit/numbers.toml lists numbers.  Each entry says

  * how the number is counted afresh, in one of these ways:

      lines    the lines of some tracked files, added up
      files    the files that a pattern of names matches
      count    the places in a tracked file that a pattern matches, or
               in several files, added up.  `after` and `before` name a
               line each, and keep the count to what is between them
      listed   the entries of a list in a TOML file, or the items of a
               list inside each, for the entries that have given values
      report   a number, or several added up, that a report states: one
               the build has just written under build/, or the kept
               report of a run outside the build.  Each pattern must be
               found there exactly once
      output   a number in what a command of this repository prints

  * where it is stated: a file, and the words around the number, with
    (N) where the number stands.

This fails unless every statement is found exactly once in its file and
states the number as counted.  So a count that changes fails the build
until the sentence is changed, and a sentence that is reworded fails it
until the table is.

In a statement, any run of spaces and line ends matches any other.  The
number may be written with commas, as 65,536; as a word, from "one" to
"twenty"; or with "million" after it.

What it does not show.

  * A number that is not in the table is not checked, and nothing finds
    a number that a document states and the table leaves out.
  * The words around a number can be wrong while the number is right.
  * A number from a run outside the build is held to the kept report of
    that run, where one is kept, and not to the present programs.
  * The history and the retrospectives are not read.  What they state
    was true on its day.

Run it inside the toolchain container, after `make differential`, which
writes the reports it reads.

Usage: tools/check_numbers.py
"""
import glob
import pathlib
import re
import subprocess
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent
TABLE = ROOT / "audit" / "numbers.toml"
KINDS = ("lines", "count", "files", "listed", "report", "output")
WORDS = ("zero one two three four five six seven eight nine ten eleven "
         "twelve thirteen fourteen fifteen sixteen seventeen eighteen "
         "nineteen twenty").split()
NUMBER = r"([0-9]+(?:,[0-9]{3})*|[A-Za-z]+)( million)?"


class Failed(Exception):
    pass


def number_of(text, million):
    """The number that the words of a statement give."""
    if text.lower() in WORDS:
        n = WORDS.index(text.lower())
    elif re.fullmatch(r"[0-9]{1,3}(,[0-9]{3})*|[0-9]+", text):
        n = int(text.replace(",", ""))
    else:
        raise Failed(f"{text!r} is not a number")
    return n * 1000000 if million else n


def stated_in(text, words):
    """The number that `text` states in `words`, which has (N) in the
    number's place.  The words must be there exactly once."""
    if words.count("(N)") != 1:
        raise Failed(f"{words!r} does not have (N) exactly once")
    pattern = _joined(words)
    found = re.findall(pattern, text)
    if len(found) != 1:
        raise Failed(f"is there {len(found)} times and not once: {words!r}")
    return number_of(found[0][0], found[0][1])


def _joined(words):
    """The pattern for words: spaces match any white space, and (N) is
    the number."""
    out = []
    for chunk in words.split():
        out.append("".join(NUMBER if part == "(N)" else re.escape(part)
                           for part in re.split(r"(\(N\))", chunk) if part))
    return r"\s+".join(out)


def between(read, part):
    """The text of a file, or of it only what is after one line and
    before another, each of which must be there once."""
    text = read(part["file"])
    for key, keep in (("after", 1), ("before", 0)):
        if key in part:
            if text.count(part[key]) != 1:
                raise Failed(f"{part['file']} has {text.count(part[key])} "
                             f"times and not once: {part[key]!r}")
            text = text.split(part[key])[keep]
    return text


def counted(entry, read, run):
    """The number of an entry, counted afresh."""
    kinds = [k for k in KINDS if k in entry]
    if len(kinds) != 1:
        raise Failed(f"has {len(kinds)} ways to count and not one")
    how, kind = entry[kinds[0]], kinds[0]
    if kind == "lines":
        return sum(len(read(name).splitlines()) for name in how)
    if kind == "count":
        return sum(len(re.findall(part["pattern"], between(read, part),
                                  re.M))
                   for part in (how if isinstance(how, list) else [how]))
    if kind == "files":
        return len(read.names(how))
    if kind == "listed":
        table = tomllib.loads(read(how["file"]))
        for key in how["table"].split("."):
            table = (table.get(key, []) if isinstance(table, dict)
                     else [x for t in table for x in t.get(key, [])])
        chosen = [t for t in table
                  if all(t.get(k) == v
                         for k, v in how.get("where", {}).items())]
        if "list" in how:
            return sum(len(t.get(how["list"], [])) for t in chosen)
        return len(chosen)
    if kind == "report":
        total = 0
        for part in how:
            found = re.findall(part["pattern"], read(part["file"]), re.M)
            if len(found) != 1:
                raise Failed(f"{part['file']} has {len(found)} times and "
                             f"not once: {part['pattern']!r}")
            total += int(found[0])
        return total
    found = re.findall(how["pattern"], run(how["argv"]), re.M)
    if len(found) != 1:
        raise Failed(f"{' '.join(how['argv'])} prints {len(found)} times "
                     f"and not once: {how['pattern']!r}")
    return int(found[0])


def check(table, read, run):
    """Check every entry.  Return (numbers, statements, documents) and
    the list of what is wrong."""
    wrong, names, places, documents = [], set(), 0, set()
    try:
        entries = tomllib.loads(table).get("number", [])
    except tomllib.TOMLDecodeError as e:
        return (0, 0, 0), [f"the table is not TOML: {e}"]
    if not entries:
        wrong.append("the table lists no number")
    for entry in entries:
        name = entry.get("name", "an entry with no name")
        if name in names:
            wrong.append(f"{name}: listed twice")
        names.add(name)
        try:
            n = counted(entry, read, run)
        except Failed as e:
            wrong.append(f"{name}: {e}")
            continue
        if not entry.get("stated"):
            wrong.append(f"{name}: stated nowhere")
        for file, words in entry.get("stated", []):
            places += 1
            documents.add(file)
            try:
                said = stated_in(read(file), words)
            except Failed as e:
                wrong.append(f"{name}: {file}: {e}")
                continue
            if said != n:
                wrong.append(f"{name}: {file} states {said} and the count "
                             f"is {n}: {words!r}")
    return (len(entries), places, len(documents)), wrong


class Tree:
    """The files of the repository."""

    def __call__(self, name):
        path = ROOT / name
        if not path.is_file():
            raise Failed(f"there is no {name}"
                         + ("; run `make differential` first"
                            if name.startswith("build/") else ""))
        return path.read_text()

    def names(self, pattern):
        return sorted(glob.glob(pattern, root_dir=ROOT))


def run_here(argv):
    done = subprocess.run(argv, cwd=ROOT, text=True, capture_output=True)
    if done.returncode != 0:
        raise Failed(f"{' '.join(argv)} fails: {done.stderr.strip()[:200]}")
    return done.stdout


GOOD = """
[[number]]
name = "lines"
lines = ["a.v"]
stated = [["doc.md", "The file is (N) lines long"]]

[[number]]
name = "listed"
listed = {file = "b.toml", table = "s", list = "names", where = {kind = "x"}}
stated = [["doc.md", "(N) x and"]]

[[number]]
name = "count"
count = [{file = "a.v", pattern = '^t', after = "one", before = "three"},
         {file = "b.toml", pattern = 'kind = "y"'}]
stated = [["doc.md", "(N) x and"]]

[[number]]
name = "files"
files = "*.v"
stated = [["doc.md", "in (N) file"]]

[[number]]
name = "report"
report = [{file = "build/r.txt", pattern = 'cases: (\\d+) inputs'},
          {file = "build/r.txt", pattern = 'more: (\\d+) inputs'}]
stated = [["doc.md", "and (N) in all"]]

[[number]]
name = "output"
output = {argv = ["say"], pattern = '(\\d+) made'}
stated = [["doc.md", "and (N), and"], ["doc.md", "of (N) and"]]
"""

# Each makes GOOD wrong in one way: what is replaced, and by what.
BAD = [
    ('lines = ["a.v"]', 'lines = ["a.v", "a.v"]'),     # another count
    ("(N) lines long", "(N) pages long"),              # words not there
    ("The file is (N) lines long", "(N)"),             # words there twice
    ("The file is (N) lines long", "The file is"),     # no place for it
    ('lines = ["a.v"]', 'lines = ["c.v"]'),            # no such file
    ("cases: (\\d+) inputs", "(\\d+) inputs"),     # twice in a report
    ('files = "*.v"', 'files = "*.w"'),                # no file of the name
    ("and (N), and", "ten (N) inputs"),                # not a number
    ('lines = ["a.v"]', 'lines = ["a.v"]\nfiles = "*.v"'),  # two ways
    ('name = "count"', 'name = "lines"'),              # a name twice
    ('stated = [["doc.md", "in (N) file"]]', ""),      # stated nowhere
    ('where = {kind = "x"}', 'where = {kind = "y"}'),  # other entries
    ("'(\\d+) made'", "'(\\d+) sold'"),            # not in the output
    ('before = "three"', 'before = "four"'),           # no such line
    (', before = "three"', ""),                        # more is counted
]


def self_test():
    """A table that the files bear out must pass, and one that they do
    not must be refused.  Return the number of wrong ones tried."""
    files = {
        "a.v": "one\ntwo\nthree\n",
        "b.toml": '[[s]]\nkind = "x"\nnames = ["p", "q"]\n'
                  '[[s]]\nkind = "y"\nnames = ["r"]\n',
        "build/r.txt": "cases: 1851 inputs\nmore: 9 inputs\n",
        "doc.md": "The file is 3\nlines long, in one file, of 65,536 and\n"
                  "65,536, and ten million inputs.  Two x and 1860 in "
                  "all.\n",
    }

    class Fake:
        def __call__(self, name):
            if name not in files:
                raise Failed(f"there is no {name}")
            return files[name]

        def names(self, pattern):
            return [n for n in files if pathlib.PurePath(n).match(pattern)]

    def run(argv):
        return "65536 made\n"

    _, wrong = check(GOOD, Fake(), run)
    if wrong:
        raise SystemExit(f"numbers: ERROR self-test: a table that the files "
                         f"bear out is refused: {wrong[0]}")
    if stated_in(files["doc.md"], "(N) inputs.") != 10000000:
        raise SystemExit("numbers: ERROR self-test: ten million is not read")
    for old, new in BAD:
        if GOOD.count(old) != 1:
            raise SystemExit(f"numbers: ERROR self-test: {old!r} is not "
                             f"once in the table of the test")
        _, wrong = check(GOOD.replace(old, new), Fake(), run)
        if not wrong:
            raise SystemExit(f"numbers: ERROR self-test: a wrong table is "
                             f"not refused: {new!r} for {old!r}")
    return len(BAD)


def main():
    ways = self_test()
    if not TABLE.is_file():
        raise Failed(f"there is no {TABLE.relative_to(ROOT)}")
    (numbers, places, documents), wrong = check(TABLE.read_text(), Tree(),
                                                run_here)
    for line in wrong:
        print(f"numbers: ERROR {line}")
    if wrong:
        return 1
    print(f"numbers: {numbers} numbers of {TABLE.relative_to(ROOT)} are "
          f"stated in {places} places of {documents} documents, each as "
          f"counted afresh")
    print(f"numbers: self-test: a table that the files do not bear out is "
          f"refused in each of {ways} ways")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Failed as e:
        print(f"numbers: ERROR {e}")
        sys.exit(1)
