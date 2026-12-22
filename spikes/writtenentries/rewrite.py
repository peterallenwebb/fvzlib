#!/usr/bin/env python3
"""Make the copy of zlib's decoder that the test runs.

Usage: rewrite.py PATCHED_TREE OUT_DIR

It takes the decoder's files from the patched tree and changes three
things, and nothing else:

- Every copy of a table entry is written field by field, as the split of
  ledger entry T0004 writes it: three reads into three variables, then
  three stores.  There are eighteen: four in inflate_table, seven in
  inflate and seven in inflateBack.  The script fails if it finds another
  number.
- inflateInit2_ sets the whole of its state to zero.  Where
  UNDEFINE_TABLES is defined, the tables of the state are given back
  contents that were never written, just after.  inflateBackInit_ sets
  nothing to zero and is left as it is.
- Three headers are given guards, so that the files can be read as one.
"""
import pathlib
import re
import sys

FILES = ["zlib.h", "zconf.h", "zutil.h", "zutil.c", "gzguts.h", "adler32.c",
         "inftrees.h", "inftrees.c", "inffast.h", "inffast.c", "inffixed.h",
         "inflate.h", "inflate.c", "infback.c"]
GUARDED = ["inftrees.h", "inffast.h", "inflate.h"]

MACRO = r"""
/* fvzlib test: a copy of a code written as the split writes it */
#define COPY_CODE(dst, src) do { \
    unsigned char copy_op_ = (src).op; \
    unsigned char copy_bits_ = (src).bits; \
    unsigned short copy_val_ = (src).val; \
    (dst).op = copy_op_; (dst).bits = copy_bits_; (dst).val = copy_val_; \
  } while (0)
"""

ZERO = "    zmemzero(state, sizeof(struct inflate_state));\n"
UNDEFINE = ZERO + """#ifdef UNDEFINE_TABLES
    /* fvzlib test: the tables are given back the undefined contents
       they had before the line above, by a copy of a structure that
       was never written. */
    { struct undefined_codes { code c[ENOUGH]; } u_;
      *(struct undefined_codes *)state->codes = u_; }
#endif
"""

# A copy into one of the two variables, in inflate and inflateBack.
INTO_VARIABLE = re.compile(r"\b(here|last) = ([^;=]+?);", re.S)


def into_variable(text):
    count = 0

    def one(m):
        nonlocal count
        rhs = " ".join(m.group(2).split())
        if not (rhs == "here" or rhs.startswith(("state->lencode[",
                                                 "state->distcode["))):
            return m.group(0)
        count += 1
        return "COPY_CODE(%s, %s);" % (m.group(1), rhs)

    return INTO_VARIABLE.sub(one, text), count


def into_table(text):
    count = text.count("*(*table)++ = here;")
    text = text.replace("*(*table)++ = here;",
                        "{ code *t_ = (*table)++; COPY_CODE(*t_, here); }")
    text, n = re.subn(r"\b(next\[[^;=]+\]) = here;", r"COPY_CODE(\1, here);",
                      text)
    return text, count + n


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    src, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    counts = {}
    for name in FILES:
        text = (src / name).read_text()
        if name in ("inflate.c", "infback.c"):
            text, counts[name] = into_variable(text)
        if name == "inftrees.c":
            text, counts[name] = into_table(text)
        if name == "inflate.c":
            if text.count(ZERO) != 1:
                sys.exit("rewrite: inflateInit2_ was expected to set its "
                         "state to zero, once")
            head, tail = text.split(ZERO, 1)
            text = head + UNDEFINE + tail
        if name == "inftrees.h":
            text += MACRO
        if name in GUARDED:
            guard = "FVZLIB_TEST_" + name.replace(".", "_").upper()
            text = "#ifndef %s\n#define %s\n%s\n#endif\n" % (guard, guard, text)
        (out / name).write_text(text)
    want = {"inftrees.c": 4, "inflate.c": 7, "infback.c": 7}
    if counts != want:
        sys.exit("rewrite: copies found %r, expected %r" % (counts, want))
    if "zmemzero" in (out / "infback.c").read_text():
        sys.exit("rewrite: inflateBackInit_ was expected to set nothing "
                 "to zero")
    print("rewrite: 18 copies written field by field: 4 in inftrees.c, "
          "7 in inflate.c, 7 in infback.c")


main()
