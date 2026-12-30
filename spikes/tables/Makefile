# The tables of inflate_table: a model of zlib's function that builds a
# decoding table from a list of code lengths, a test of the model against
# pristine zlib's function, and proofs about the model: that a lookup in
# its table gives what the specification's code reads, exactly; which
# lists it refuses; that each place a lookup reads was written; that
# each step of the loop stays within the table; that zlib's sorting
# gives the order the model takes; that the fixed tables decode the
# fixed codes; and that the room zlib allows is enough for every code
# that inflate can ask a table for.
# An exploration for Milestone 3's question 4 and for the proof of
# zlib's C that is to come.  Needs the pinned toolchain.  It uses no
# VST: nothing here is about zlib's C.
#
#   make         compile the proofs; check that the wrong versions fail;
#                check the axioms; and test the model against pristine
#                zlib on 20,000 lists, with the wrong versions that the
#                test has to tell from zlib
#   make wrong   the wrong versions that have to stop a proof, alone
#   make test    the test on 20,000 lists, alone
#   make test-all
#                the test on 100,000 lists.  It takes about 34 minutes, so
#                it is not part of `make`.
#   make clean   remove build products
#
# This reads the built files of spec/format, and the source of pristine
# zlib 1.4 that `make differential` makes at the top of the repository.
# `make full` runs that before the spikes.  Called by itself, run
# `make differential` at the top first.
#
# zlib is built here, from that source unchanged, with the address and
# undefined-behaviour checkers, and the build is refused if zlib's own
# code for the tables does not hold both.
#
# The programs and what the test prints go to build/tables.  This is
# exploratory and not part of `make check`.

ROOT     := ../..
PRISTINE := $(ROOT)/build/zlib-pristine
OUT      := $(ROOT)/build/tables
CHECKED  := $(OUT)/zlib-checked
CHECKERS := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all
CFLAGS := $(CHECKERS) -Wall -Wextra -Werror -I $(CHECKED)
FLAGS := -Q . "" -Q $(ROOT)/spec/format fvzlib.format
# The same without this directory, for a file compiled in another one.
HERE  := $(CURDIR)
DEPS  := -Q $(HERE)/$(ROOT)/spec/format fvzlib.format
FILES := Table Lemmas Accepts Single InOrder Walk Filled Tile Agrees \
         Decodes Order Multi General Final One Total Means Inffixed \
         Fixed FinalExamples Fast Checks Safe Written Sort Room Exact \
         Count Opens Lengths Enough Check Returned Refused Review

# How many lists `make test` and `make test-all` make.
LISTS     := 20000
LISTS_ALL := 100000

.PHONY: all needs wrong programs test test-all clean
all:
	python3 -B $(ROOT)/tools/compile_each.py --flags '$(FLAGS)' $(FILES)
	$(MAKE) wrong
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .
	$(MAKE) test

# Each wrong version is a change to one of the files, which has to stop
# a named proof.
wrong:
	python3 -B wrong.py --flags '$(FLAGS)'

needs:
	@test -f $(PRISTINE)/inftrees.c \
	  || { echo "tables: ERROR pristine zlib is not there; run 'make differential' at the top first"; \
	       exit 1; }
	@mkdir -p $(OUT)

# programs.py compiles the model in directories of its own, so that the
# OCaml that Rocq writes is not left among the sources.  What Rocq wrote
# is compiled with warnings off.  driver.ml is compiled with the
# compiler's usual warnings, and must draw none.
programs: needs
	rm -rf $(OUT)/programs
	python3 -B programs.py --flags '$(DEPS)' --out $(OUT)
	rm -rf $(CHECKED)
	cp -R $(PRISTINE) $(CHECKED)
	cd $(CHECKED) && CFLAGS='$(CHECKERS)' ./configure --static \
	    > configure.log 2>&1 || { cat configure.log; exit 1; }
	cd $(CHECKED) && env -u MAKEFLAGS make libz.a > make.log 2>&1 \
	  || { tail -n 20 make.log; exit 1; }
	@for c in __asan_ __ubsan_; do \
	  nm $(CHECKED)/inftrees.o | grep -q $$c \
	    || { echo "tables: ERROR inftrees.o of zlib was built without $$c"; \
	         exit 1; }; \
	done
	$(CC) $(CFLAGS) tables.c $(CHECKED)/libz.a -o $(OUT)/ztables

TEST = python3 -B test.py --zlib $(OUT)/ztables --programs $(OUT)/programs \
	    --wrong $$(python3 -B programs.py --names)

test: programs
	$(TEST) --lists $(LISTS) --out $(OUT)/test

test-all: programs
	$(TEST) --lists $(LISTS_ALL) --out $(OUT)/all

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
	rm -rf wrong
