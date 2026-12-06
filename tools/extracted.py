#!/usr/bin/env python3
"""The reference decoders, extracted to OCaml, for the differential test.

tests/extracted/Extract.v has Rocq write the four decoders out as an OCaml
program, and tests/extracted/driver.ml reads inputs and prints what they
answer.  This module builds the program and runs it.

Why: inside Rocq a decoder takes about a tenth of a second for an input.
The extracted program is for sets of inputs too large for that.

What is trusted, and how it is tied down.  Extraction is a step with no
proof behind it here, and so are the OCaml compiler and driver.ml.  So
what the program prints is not relied on by itself.  In `make
differential` the program is run on every input of the fixed set, and the
generated Rocq files then state, for each input, the exact answer the
program printed.  Rocq's kernel checks those statements by running the
Rocq decoders.  So on the fixed set the program and the Rocq decoders are
known to answer the same: the same of decoded, invalid, incomplete and
needs a dictionary, the same data, the same number of bytes used, the
same identifier.  Outside the fixed set nothing ties them but extraction.

Nothing is mapped to a type of OCaml.  Rocq's numbers, lists and booleans
are extracted as data types.
"""
import dataclasses
import hashlib
import pathlib
import shutil
import subprocess
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
SOURCES = ROOT / "tests" / "extracted"
PROGRAM = "extracted_decoders"
KINDS = ("deflate", "zlib")


class Failed(Exception):
    pass


@dataclasses.dataclass(frozen=True)
class Answer:
    kind: str               # decoded, invalid, incomplete, dictionary
    used: int = None
    data: bytes = None
    id: int = None

    def __str__(self):
        if self.kind == "decoded":
            return (f"decoded, {len(self.data)} bytes of data from "
                    f"{self.used} of input")
        if self.kind == "dictionary":
            return f"dictionary {self.id}"
        return self.kind

    def term(self):
        """The Rocq term of DeflateHarness.v and ZlibHarness.v that
        requires exactly this answer."""
        if self.kind == "decoded":
            return f'Decodes "{self.data.hex()}" {self.used}'
        if self.kind == "dictionary":
            return f"Asks {self.id}"
        return "Rejects" if self.kind == "invalid" else "Stops"


def run(cmd, cwd, text=None, timeout=1800, before=None):
    return subprocess.run(cmd, cwd=cwd, input=text, text=True,
                          timeout=timeout, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, preexec_fn=before)


def steps(todo, where):
    for cmd, what in todo:
        done = run(cmd, where)
        if done.returncode != 0 or done.stderr.strip():
            raise Failed(f"{what} failed\n{done.stdout[-2000:]}"
                         f"{done.stderr[-4000:]}")


def extract(where, flags):
    """Have Rocq write decoders.ml and decoders.mli in a new directory
    `where`.  `flags` are those of `rocq compile` for the
    specifications."""
    if where.exists():
        shutil.rmtree(where)
    where.mkdir(parents=True)
    for name in ("Extract.v", "driver.ml"):
        shutil.copy(SOURCES / name, where)
    steps([(["rocq", "compile", *flags, "Extract.v"], "extraction")], where)


def compile_program(where):
    """Compile what extract() wrote, with driver.ml, to the program."""
    steps([
        # What Rocq wrote is compiled with warnings off: it is not
        # written to please a reader.  driver.ml is compiled with the
        # compiler's usual warnings, and must draw none.
        (["ocamlfind", "ocamlopt", "-w", "-a", "-c", "decoders.mli",
          "decoders.ml"], "compiling the extracted decoders"),
        (["ocamlfind", "ocamlopt", "decoders.cmx", "driver.ml",
          "-o", PROGRAM], "compiling driver.ml"),
    ], where)


def answer_of(word, where):
    parts = word.split(":")
    if parts[0] == "decoded" and len(parts) == 3:
        return Answer("decoded", used=int(parts[1]),
                      data=b"" if parts[2] == "-" else bytes.fromhex(parts[2]))
    if parts[0] == "dictionary" and len(parts) == 2:
        return Answer("dictionary", id=int(parts[1]))
    if word in ("invalid", "incomplete"):
        return Answer(word)
    raise Failed(f"{where}: cannot read the extracted decoder's answer "
                 f"{word[:60]}")


class Decoders:
    """The extracted program, built in a directory of its own."""

    def __init__(self, where, flags, extracted=False):
        """Extract and compile.  `where` is a directory to build in, and
        `flags` are those of `rocq compile` for the specifications.  With
        `extracted`, extract() has been called for `where` already."""
        self.where = where
        if not extracted:
            extract(where, flags)
        compile_program(where)
        self.lines = len((where / "decoders.ml").read_text().splitlines())
        self.sha256 = hashlib.sha256(
            (where / PROGRAM).read_bytes()).hexdigest()
        self.took = ""      # how long the last call of ask() took

    def ask(self, kind, inputs, timeout=1800, before=None):
        """The two answers, of the RFCs' reading and of zlib's, for each
        (name, bytes) of `inputs`.  `before` is called in the program's
        process before it starts, to set limits."""
        if kind not in KINDS:
            raise Failed(f"no extracted decoders for {kind}")
        text = "".join(f"{name} {data.hex() or '-'}\n"
                       for name, data in inputs)
        began = time.time()
        out = run([f"./{PROGRAM}", kind], self.where, text, timeout,
                  before)
        seconds = max(time.time() - began, 0.001)
        self.took = (f"{len(inputs)} inputs, "
                     f"{sum(len(data) for _, data in inputs)} bytes, in "
                     f"{seconds:.1f} seconds, {round(len(inputs) / seconds)} "
                     f"inputs a second")
        if out.returncode != 0 or out.stderr:
            raise Failed(f"the extracted decoders exited with status "
                         f"{out.returncode}\n{out.stderr[-4000:]}")
        rows = [line.split() for line in out.stdout.splitlines()]
        if [r[0] for r in rows] != [name for name, _ in inputs]:
            raise Failed("the extracted decoders did not print one line "
                         "for each input")
        answers = []
        for row in rows:
            if len(row) != 3:
                raise Failed(f"{row[0]}: the extracted decoders did not "
                             f"print two answers")
            answers.append((answer_of(row[1], row[0]),
                            answer_of(row[2], row[0])))
        return answers
