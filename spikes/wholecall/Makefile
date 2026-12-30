# The whole call: the function of step 4 with the flush value, the
# window's memory and zlib's counters, giving its answer in the words of
# the draft obligations.  A trial of it against pristine zlib, call by
# call.  And proofs: that every run of it meets those obligations and
# writes no more than 1,032 bytes for each byte it uses, and that a
# caller's loop over it stops, of a zlib stream and of a raw Deflate
# stream; and that uncompress2, as a program over it, meets the second
# relation.  And a trial of that program against zlib's uncompress2.
# An exploration for steps 4 and 6 of Milestone 4.  Needs the pinned
# toolchain.  It uses no VST: nothing here is about zlib's C.
#
#   make         compile the proofs; check that the wrong versions fail;
#                check the axioms; and run the two trials on one input
#                in eight: the function against pristine zlib, call by
#                call, and uncompress2 as a program against zlib's
#                uncompress2, each with the wrong versions that the
#                trial has to tell from zlib
#   make wrong   the wrong versions that have to stop a proof, alone
#   make trial   the two trials on one input in eight, alone
#   make trial-all
#                the two trials on every input.  They take about
#                thirteen minutes, so they are not part of `make`.
#   make clean   remove build products
#
# This reads the built files of spec/format and spec/api, and of two
# other spikes: ../shortread, whose function this one is built over,
# and ../streamobligations, in whose words it answers.
# It reads two things that `make differential` makes at the top of the
# repository: the source of pristine zlib 1.4, and the inputs of the
# differential test as it gave them.  `make full` runs that before the
# spikes.  Called by itself, run `make differential` at the top first.
#
# zlib is built here, from that source unchanged, with the address and
# undefined-behaviour checkers, and the build is refused if zlib's own
# code for inflate does not hold both.
#
# The programs and what the trial prints go to build/wholecall.  This is
# exploratory and not part of `make check`.

ROOT     := ../..
WORK     := $(ROOT)/build/differential
PRISTINE := $(ROOT)/build/zlib-pristine
OUT      := $(ROOT)/build/wholecall
CHECKED  := $(OUT)/zlib-checked
CHECKERS := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all
RAW_GIVEN  := $(firstword $(sort $(wildcard $(WORK)/given/*.deflate_cases.plain.txt)))
ZLIB_GIVEN := $(firstword $(sort $(wildcard $(WORK)/given/*.zlib_cases.plain.txt)))
CFLAGS := $(CHECKERS) -Wall -Wextra -Werror -I $(CHECKED)
FLAGS := -Q . "" -Q ../shortread "" -Q ../streamobligations "" \
         -Q $(ROOT)/spec/format fvzlib.format \
         -Q $(ROOT)/spec/api fvzlib.api
# The same without this directory, for a file compiled in another one.
HERE  := $(CURDIR)
DEPS  := -Q $(HERE)/../shortread "" -Q $(HERE)/../streamobligations "" \
         -Q $(HERE)/$(ROOT)/spec/format fvzlib.format \
         -Q $(HERE)/$(ROOT)/spec/api fvzlib.api
AWAY  := -Q $(HERE) "" $(DEPS)
FILES := Whole WholeFacts WholeWritten WholeHeader WholeEnd WholeExact \
         WholeBytes WholeExpands WholeMeets WholeRaw WholeLoop \
         WholeUncompress DeliversItems DeliversSeen DeliversData \
         DeliversZlib WholeDelivers Reserved WholeObliged WholeLife

# One input in this many is used by `make trial`.
SHARE := 8

# The wrong versions of uncompress2 as a program that uvariants.py
# builds, by name.
UVARIANTS := the-whole-source-again all-the-source-used the-last-return \
             only-what-was-written finish-at-every-call \
             the-state-given-back-first
UWRONGS := $(foreach v,$(UVARIANTS),--wrong $(v)=$(OUT)/uvariants/$(v)/umodel)

# The wrong versions of the function that variants.py builds, by name.
VARIANTS := finish-asks raw-end-quiet end-asks refused-counts finish-ok \
            sync-is-finish refusal-forgotten asks-twice raw-adler-one
WRONGS := $(foreach v,$(VARIANTS),--wrong $(v)=$(OUT)/variants/$(v)/model)

.PHONY: all needs wrong programs trial trial-all clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C ../streamobligations
	$(MAKE) -C ../shortread
endif
	python3 -B obliged.py --check
	python3 -B $(ROOT)/tools/compile_each.py --flags '$(FLAGS)' $(FILES)
	$(MAKE) wrong
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .
	$(MAKE) trial

# Each wrong version is a change to one of the files, which has to stop
# a named proof.
wrong:
	python3 -B wrong.py --flags '$(FLAGS)'

needs:
	@test -f $(PRISTINE)/inflate.c && test -n "$(RAW_GIVEN)" \
	    && test -n "$(ZLIB_GIVEN)" \
	  || { echo "wholecall: ERROR pristine zlib or the inputs of the differential test are not there; run 'make differential' at the top first"; \
	       exit 1; }
	@mkdir -p $(OUT)

# Extract.v is compiled in the build directory, so that the OCaml it
# writes is not left among the sources.  What Rocq wrote is compiled with
# warnings off.  driver.ml is compiled with the compiler's usual
# warnings, and must draw none.
programs: needs
	rm -rf $(OUT)/extract
	mkdir -p $(OUT)/extract
	cp Extract.v driver.ml $(OUT)/extract
	cd $(OUT)/extract && rocq compile $(AWAY) Extract.v
	cd $(OUT)/extract && ocamlfind ocamlopt -w -a -c wholecall.mli wholecall.ml
	cd $(OUT)/extract && ocamlfind ocamlopt wholecall.cmx driver.ml -o ../model 2>&1 \
	  | { ! grep . ; }
	python3 -B variants.py --flags '$(DEPS)' --out $(OUT)
	rm -rf $(CHECKED)
	cp -R $(PRISTINE) $(CHECKED)
	cd $(CHECKED) && CFLAGS='$(CHECKERS)' ./configure --static \
	    > configure.log 2>&1 || { cat configure.log; exit 1; }
	cd $(CHECKED) && env -u MAKEFLAGS make libz.a > make.log 2>&1 \
	  || { tail -n 20 make.log; exit 1; }
	@for o in inflate inffast inftrees; do \
	  for c in __asan_ __ubsan_; do \
	    nm $(CHECKED)/$$o.o | grep -q $$c \
	      || { echo "wholecall: ERROR $$o.o of zlib was built without $$c"; \
	           exit 1; }; \
	  done; \
	done
	$(CC) $(CFLAGS) calls.c $(CHECKED)/libz.a -o $(OUT)/zcalls
	@nm $(CHECKED)/uncompr.o | grep -q __asan_ \
	  || { echo "wholecall: ERROR uncompr.o of zlib was built without the address checker"; \
	       exit 1; }
	$(CC) $(CFLAGS) ucalls.c $(CHECKED)/libz.a \
	    -Wl,--wrap=zcalloc,--wrap=zcfree,--wrap=inflate -o $(OUT)/zucalls
	rm -rf $(OUT)/uextract $(OUT)/uvariants
	mkdir -p $(OUT)/uextract
	cp ExtractU.v $(OUT)/uextract
	cd $(OUT)/uextract && rocq compile $(AWAY) ExtractU.v
	cd $(OUT)/uextract && ocamlfind ocamldep -sort *.mli *.ml > sorted.txt
	cd $(OUT)/uextract && ocamlfind ocamlopt -w -a -c $$(cat sorted.txt)
	cd $(OUT)/uextract && tr ' ' '\n' < sorted.txt | grep '\.ml$$' \
	  | sed 's/\.ml$$/.cmx/' | tr '\n' ' ' > order.txt
	cp driveru.ml $(OUT)/uextract
	cd $(OUT)/uextract && ocamlfind ocamlopt $$(cat order.txt) driveru.ml -o ../umodel 2>&1 \
	  | { ! grep . ; }
	python3 -B uvariants.py --built $(OUT)/uextract --out $(OUT)

TRIAL := python3 -B trial.py --zlib $(OUT)/zcalls --model $(OUT)/model \
	    --raw $(RAW_GIVEN) --wrapped $(ZLIB_GIVEN) $(WRONGS)

UTRIAL := python3 -B utrial.py --zlib $(OUT)/zucalls --model $(OUT)/umodel \
	    --raw $(RAW_GIVEN) --wrapped $(ZLIB_GIVEN) $(UWRONGS)

trial: programs
	$(TRIAL) --out $(OUT)/trial --share $(SHARE)
	$(UTRIAL) --out $(OUT)/trial --share $(SHARE)

trial-all: programs
	$(TRIAL) --out $(OUT)/all
	$(UTRIAL) --out $(OUT)/all

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
	rm -rf wrong
