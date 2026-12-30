# The test of step 5 of Milestone 4, call by call: the whole call of
# inflate with any window, against pristine zlib, on a fixed and
# numbered set of cases.  And a proof that the function tested, asked
# for the 32K window, is the function the theorems of spikes/wholecall
# are about.  Needs the pinned toolchain.  It uses no VST: nothing here
# is about zlib's C.
#
#   make         compile the proofs and the kept runs; check that the
#                wrong versions fail; check the axioms; run one case in
#                sixteen of the set, and the kept runs, through two
#                builds of pristine zlib and the function; try "the
#                same place" against zlib on every input; and ask zlib
#                which window settings it takes (edge.c)
#   make wrong   the wrong versions that have to stop a proof, alone
#   make test    the test on one case in sixteen, and "the same place",
#                alone
#   make test-all
#                the test on every case of the set.  It takes most of
#                an hour, so it is not part of `make`.
#   make test-refused
#                each case of the set whose answers were drawn as
#                granted or as a mix, again with every request for
#                memory refused.  About 22 minutes, so it is not part
#                of `make`.
#   make new-set write SET.json anew, under the next number, after a
#                change to the inputs, the ways they are cut, the fields
#                compared, or what is planted
#   make clean   remove build products
#
# This reads the built files of spec/format and spec/api, and of four
# other spikes: ../shortread, ../windows and ../wholecall, whose
# functions this one is put together from, and ../streamobligations, in
# whose words it answers.  From ../windows it also reads craft.py and
# made.c, which make inputs.
# It reads two things that `make differential` makes at the top of the
# repository: the source of pristine zlib 1.4, and the inputs of the
# differential test as it gave them.  `make full` runs that before the
# spikes.  Called by itself, run `make differential` at the top first.
#
# zlib is built here twice from that source unchanged: with the address
# and undefined-behaviour checkers, and plainly with -O2.  The build is
# refused if zlib's own code for inflate does not hold both checkers in
# the first.
#
# The programs, the inputs made and what the test prints go to
# build/callbycall.  This is exploratory and not part of `make check`.

ROOT     := ../..
WORK     := $(ROOT)/build/differential
PRISTINE := $(ROOT)/build/zlib-pristine
OUT      := $(ROOT)/build/callbycall
CHECKED  := $(OUT)/zlib-checked
PLAIN    := $(OUT)/zlib-plain
CHECKERS := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all
RAW_GIVEN  := $(firstword $(sort $(wildcard $(WORK)/given/*.deflate_cases.plain.txt)))
ZLIB_GIVEN := $(firstword $(sort $(wildcard $(WORK)/given/*.zlib_cases.plain.txt)))
CFLAGS := $(CHECKERS) -Wall -Wextra -Werror -I $(CHECKED)
FLAGS := -Q . "" -Q ../shortread "" -Q ../streamobligations "" \
         -Q ../windows "" -Q ../wholecall "" \
         -Q $(ROOT)/spec/format fvzlib.format \
         -Q $(ROOT)/spec/api fvzlib.api
# The same without this directory, for a file compiled in another one.
HERE  := $(CURDIR)
DEPS  := -Q $(HERE)/../shortread "" -Q $(HERE)/../streamobligations "" \
         -Q $(HERE)/../windows "" -Q $(HERE)/../wholecall "" \
         -Q $(HERE)/$(ROOT)/spec/format fvzlib.format \
         -Q $(HERE)/$(ROOT)/spec/api fvzlib.api
AWAY  := -Q $(HERE) "" $(DEPS)
FILES := AnyWindow AnyWindow15 AnyWindowRuns Taken

# One case in this many is run by `make test`, and each wrong version of
# the function on this many of them.
SHARE := 16
WRONG_CASES := 2000

# The wrong versions of the function that variants.py builds, by name.
VARIANTS := $(shell python3 -B variants.py --list)
WRONGS := $(foreach v,$(VARIANTS),--wrong $(v)=$(OUT)/variants/$(v)/model)

.PHONY: all needs wrong programs test test-all test-refused reserved new-set new-refused clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C ../streamobligations
	$(MAKE) -C ../shortread
	$(MAKE) -C ../windows
	$(MAKE) -C ../wholecall
endif
	python3 -B $(ROOT)/tools/compile_each.py --flags '$(FLAGS)' $(FILES)
	$(MAKE) wrong
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .
	$(MAKE) test

# Each wrong version is a change to one of the files, which has to stop
# a named proof.
wrong:
	python3 -B wrong.py --flags '$(FLAGS)'

needs:
	@test -f $(PRISTINE)/inflate.c && test -n "$(RAW_GIVEN)" \
	    && test -n "$(ZLIB_GIVEN)" \
	  || { echo "callbycall: ERROR pristine zlib or the inputs of the differential test are not there; run 'make differential' at the top first"; \
	       exit 1; }
	@mkdir -p $(OUT)

# Extract.v is compiled in the build directory, so that the OCaml it
# writes is not left among the sources.  What Rocq wrote is compiled with
# warnings off.  driver.ml is compiled with the compiler's usual
# warnings, and must draw none.  The inputs are made here: the streams
# made by hand, and those that zlib's own deflate makes.
programs: needs
	rm -rf $(OUT)/extract
	mkdir -p $(OUT)/extract
	cp Extract.v driver.ml $(OUT)/extract
	cd $(OUT)/extract && rocq compile $(AWAY) Extract.v
	cd $(OUT)/extract && ocamlfind ocamlopt -w -a -c anywindow.mli anywindow.ml
	cd $(OUT)/extract && ocamlfind ocamlopt anywindow.cmx driver.ml -o ../model 2>&1 \
	  | { ! grep . ; }
	python3 -B variants.py --flags '$(DEPS)' --out $(OUT)
	rm -rf $(CHECKED) $(PLAIN)
	cp -R $(PRISTINE) $(CHECKED)
	cd $(CHECKED) && CFLAGS='$(CHECKERS)' ./configure --static \
	    > configure.log 2>&1 || { cat configure.log; exit 1; }
	cd $(CHECKED) && env -u MAKEFLAGS make libz.a > make.log 2>&1 \
	  || { tail -n 20 make.log; exit 1; }
	@for o in inflate inffast inftrees; do \
	  for c in __asan_ __ubsan_; do \
	    nm $(CHECKED)/$$o.o | grep -q $$c \
	      || { echo "callbycall: ERROR $$o.o of zlib was built without $$c"; \
	           exit 1; }; \
	  done; \
	done
	cp -R $(PRISTINE) $(PLAIN)
	cd $(PLAIN) && CFLAGS='-O2' ./configure --static \
	    > configure.log 2>&1 || { cat configure.log; exit 1; }
	cd $(PLAIN) && env -u MAKEFLAGS make libz.a > make.log 2>&1 \
	  || { tail -n 20 make.log; exit 1; }
	@! nm $(PLAIN)/inflate.o | grep -q -e __asan_ -e __ubsan_ \
	  || { echo "callbycall: ERROR the plain build of zlib has a checker"; \
	       exit 1; }
	$(CC) $(CFLAGS) calls.c $(CHECKED)/libz.a -o $(OUT)/zcalls
	$(CC) -O2 -Wall -Wextra -Werror -I $(PLAIN) calls.c $(PLAIN)/libz.a \
	    -o $(OUT)/zcalls-plain
	$(CC) $(CFLAGS) place.c $(CHECKED)/libz.a -o $(OUT)/zplace
	$(CC) $(CFLAGS) edge.c $(CHECKED)/libz.a -o $(OUT)/zedge
	$(CC) $(CFLAGS) ../windows/made.c $(CHECKED)/libz.a -o $(OUT)/made
	python3 -B ../windows/craft.py > $(OUT)/crafted.txt
	$(OUT)/made raw > $(OUT)/made-raw.txt
	$(OUT)/made zlib > $(OUT)/made-zlib.txt

TEST := python3 -B test.py --zlib $(OUT)/zcalls \
	    --zlib-plain $(OUT)/zcalls-plain --model $(OUT)/model \
	    --raw $(RAW_GIVEN) --wrapped $(ZLIB_GIVEN) \
	    --crafted $(OUT)/crafted.txt --made-raw $(OUT)/made-raw.txt \
	    --made-zlib $(OUT)/made-zlib.txt --set SET.json $(WRONGS)
# The same with each case refused again: REFUSED.json holds the count
# and the SHA-256 of the cases made from the set.
AGAIN := $(TEST) --refused-again --refused-set REFUSED.json

PLACE := python3 -B place.py --zlib $(OUT)/zplace --raw $(RAW_GIVEN) \
	    --wrapped $(ZLIB_GIVEN)

# The window at the edge, of zlib alone; and the same with one expected
# answer made wrong, which has to fail.
EDGE := $(OUT)/zedge && { ! $(OUT)/zedge wrong > /dev/null \
	    || { echo "callbycall: ERROR edge passes with a wrong answer expected"; exit 1; }; }

# Obligation 27, a first block of the reserved type, on zlib and on the
# function; and the same with the rule made wrong, and with zlib's
# answers made wrong, each of which has to break the check.
RESERVED := python3 -B reserved.py --zlib $(OUT)/zcalls \
	    --zlib-plain $(OUT)/zcalls-plain --model $(OUT)/model
RESERVED_RULES := the-byte-after-is-used refused-with-z-buf-error \
                  any-block-type-is-refused
RESERVED_ANSWERS := a-byte-written the-byte-not-used memory-asked-for \
                    goes-on a-byte-more-used

test: programs
	$(TEST) --out $(OUT)/test --share $(SHARE) --wrong-cases $(WRONG_CASES)
	$(AGAIN) --out $(OUT)/again-test --share $(SHARE) \
	    --wrong-cases $(WRONG_CASES)
	$(PLACE)
	$(EDGE)
	$(MAKE) reserved

test-refused: programs
	$(AGAIN) --out $(OUT)/again

test-all: programs
	$(TEST) --out $(OUT)/all
	$(PLACE)
	$(EDGE)
	$(MAKE) reserved

new-set: programs
	$(TEST) --out $(OUT)/test --new-set

# Writes REFUSED.json from the set as it is.  The set is not changed.
reserved:
	$(RESERVED)
	@for w in $(RESERVED_RULES); do \
	  $(RESERVED) --wrong-rule $$w || exit 1; \
	done
	@for w in $(RESERVED_ANSWERS); do \
	  $(RESERVED) --wrong-answer $$w || exit 1; \
	done

new-refused: programs
	$(AGAIN) --out $(OUT)/again-test --new-refused

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
	rm -rf wrong
