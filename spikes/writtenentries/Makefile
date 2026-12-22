# Whether zlib copies only table entries that were written: a test in
# CompCert's interpreter.  Needs the pinned toolchain, and the patched
# zlib tree: run `make check` at the top of the repository first.
#
#   make        make a copy of the decoder with its eighteen copies of a
#               table entry written field by field; make the streams;
#               run the decoder on them in the interpreter, with
#               inflate's tables undefined after init, and hold each
#               result to that of the same program built by gcc; then
#               try six damaged decoders, and check that the interpreter
#               stops on those that leave something unwritten
#   make BOTH=1 the same, and the decoder also as it is, with the tables
#               of inflate set to zero by inflateInit2_
#   make clean  remove what was made
#
#   DAMAGED     how many damaged streams are drawn; 200 unless given.
#               600 was run once, on 2026-12-22.
#   JOBS        how many interpreters run at once; 2 unless given
#   PART        how many streams one interpreter is given; 4 unless
#               given.  The interpreter keeps what freed memory held: on
#               2026-12-22 one that was given all the streams was killed
#               after ten minutes, and with eight it held 2.8 GB.
#
# Nothing here is Rocq, and nothing is proven.  What is made goes to
# build/writtenentries at the top of the repository, which is not kept.
# This is exploratory and not part of `make check`.

ROOT    := ../..
OUT     := $(ROOT)/build/writtenentries
DAMAGED ?= 200
JOBS    ?= 2
PART    ?= 4

.PHONY: all clean
all:
	python3 -B rewrite.py $(ROOT)/build/zlib-patched $(OUT)/z
	python3 -B gen.py $(OUT)/cases.h $(DAMAGED)
	python3 -B gen.py $(OUT)/small.h 0 small
	python3 -B run.py $(OUT) cases.h --undefine --batch $(PART) --jobs $(JOBS)
ifdef BOTH
	python3 -B run.py $(OUT) cases.h --batch $(PART) --jobs $(JOBS)
endif
	python3 -B damaged.py $(OUT)

clean:
	rm -rf $(OUT)
