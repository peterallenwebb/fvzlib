#!/usr/bin/env python3
"""Make the file that proves one form of a function, and compile it.

usage: form.py NAME SCRIPT [flags for rocq compile]

NAME.form says what the form is.  SCRIPT is the proof script, which is
the same text for every form.  The file made_NAME.v is the two put
together, with one line in front that says so.  It is then compiled.

Rocq reports a failing step by its line in made_NAME.v.  For each such
report this prints the file the line came from, and its line there.
"""
import re
import subprocess
import sys


def main() -> int:
    name, script, flags = sys.argv[1], sys.argv[2], sys.argv[3:]
    form = f"{name}.form"
    made = f"made_{name}.v"
    with open(form) as f:
        head = f.readlines()
    with open(script) as f:
        body = f.readlines()
    if head and not head[-1].endswith("\n"):
        head[-1] += "\n"
    banner = (f"(* Made from {form} and {script} by form.py."
              f"  Change those, and not this file. *)\n")
    with open(made, "w") as f:
        f.write(banner)
        f.writelines(head)
        f.writelines(body)

    def origin(line: int) -> str:
        if line <= 1:
            return f"{made}, the line that form.py wrote"
        if line <= 1 + len(head):
            return f"{form}, line {line - 1}"
        return f"{script}, line {line - 1 - len(head)}"

    place = re.compile(r'File "(?:\./)?' + re.escape(made) + r'", line (\d+)')
    run = subprocess.run(["rocq", "compile", *flags, made],
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         text=True)
    for text in run.stdout.splitlines():
        print(text)
        found = place.search(text)
        if found:
            print(f"  form.py: that is {origin(int(found.group(1)))}")
    return run.returncode


if __name__ == "__main__":
    sys.exit(main())
