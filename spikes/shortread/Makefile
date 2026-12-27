# A Deflate decoder that stops at a short read and goes on, built from
# the readers of Milestone 2.  An exploration for step 4 of Milestone 4.
# Needs the pinned toolchain.  It uses no VST: nothing here is about
# zlib's C.
#
#   make         compile the proofs and the examples; check that the wrong
#                versions fail; check the axioms; and run the decoder
#                against pristine zlib, call by call, on one input in
#                four
#   make wrong   the wrong versions, alone
#   make trial   the trial against pristine zlib on one input in four,
#                alone.  Its third part, the fast decoder and the fast
#                function with room on every input whole, and their
#                times, always uses every input.  Then the trial of the
#                zlib stream around the function, on one zlib stream in
#                eight.
#   make trial-all
#                both trials on every input.  They take most of an hour,
#                so they are not part of `make`.
#   make clean   remove build products
#
# This reads two things that `make differential` makes at the top of the
# repository: the source of pristine zlib 1.4, and the inputs of the
# differential test as it gave them: the raw Deflate inputs, the zlib
# streams, and every header of two bytes.  `make full` runs that
# before the spikes.  Called by itself, run `make differential` at the
# top first.  It reads the built files of spec/format and spec/api, and
# of one other spike: ../streamobligations, for Settles.v and
# CallSettles.v, the first of which proves
# two facts that two runs of zlib there stand on.
#
# zlib is built here, from that source unchanged, with the address and
# undefined-behaviour checkers, and the build is refused if zlib's own
# code for inflate does not hold both.  The library that `make
# differential` builds from the pristine source has neither.
#
# The programs and what the trial prints go to build/shortread.
# This is exploratory and not part of `make check`.

ROOT     := ../..
WORK     := $(ROOT)/build/differential
PRISTINE := $(ROOT)/build/zlib-pristine
OUT      := $(ROOT)/build/shortread
CHECKED  := $(OUT)/zlib-checked
CHECKERS := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all
# The raw Deflate inputs of the differential test, each whole on a line.
RAW_GIVEN := $(firstword $(sort $(wildcard $(WORK)/given/*.deflate_cases.plain.txt)))
# Its zlib streams, each whole on a line, and after them every header of
# two bytes.  ztrial.py refuses a second file that is not those headers.
ZLIB_GIVENS := $(sort $(wildcard $(WORK)/given/*.zlib_cases.plain.txt))
ZLIB_GIVEN := $(firstword $(ZLIB_GIVENS))
HEADERS    := $(word 2,$(ZLIB_GIVENS))
CFLAGS := $(CHECKERS) -Wall -Wextra -Werror -I $(CHECKED)
FLAGS := -Q . "" -Q ../streamobligations "" \
         -Q $(ROOT)/spec/format fvzlib.format \
         -Q $(ROOT)/spec/api fvzlib.api
# The same, for a file compiled in another directory.
HERE  := $(CURDIR)
AWAY  := -Q $(HERE) "" -Q $(HERE)/$(ROOT)/spec/format fvzlib.format \
         -Q $(HERE)/$(ROOT)/spec/api fvzlib.api
FILES := Resume Items Timing Examples Room RoomEnd Fast RoomProgress \
         RoomPieces FastRoom Schedules Call CallEnd ZCall \
         ZCallOne Needs CallTook CallRefuse CallEnds CallGives \
         CallAny OneCaller TotalCalls Settles CallSettles

# One input in this many is used by `make trial`, and one zlib stream in
# this many.
SHARE := 4
ZSHARE := 8

.PHONY: all needs wrong programs trial trial-all clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C $(ROOT)
	$(MAKE) -C ../streamobligations DEPS_BUILT=1
endif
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
	    && test -n "$(ZLIB_GIVEN)" && test -n "$(HEADERS)" \
	  || { echo "shortread: ERROR pristine zlib or the inputs of the differential test are not there; run 'make differential' at the top first"; \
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
	cd $(OUT)/extract && ocamlfind ocamlopt -w -a -c pieces.mli pieces.ml
	cd $(OUT)/extract && ocamlfind ocamlopt pieces.cmx driver.ml -o ../model 2>&1 \
	  | { ! grep . ; }
	rm -rf $(CHECKED)
	cp -R $(PRISTINE) $(CHECKED)
	cd $(CHECKED) && CFLAGS='$(CHECKERS)' ./configure --static \
	    > configure.log 2>&1 || { cat configure.log; exit 1; }
	cd $(CHECKED) && env -u MAKEFLAGS make libz.a > make.log 2>&1 \
	  || { tail -n 20 make.log; exit 1; }
	@for o in inflate inffast inftrees; do \
	  for c in __asan_ __ubsan_; do \
	    nm $(CHECKED)/$$o.o | grep -q $$c \
	      || { echo "shortread: ERROR $$o.o of zlib was built without $$c"; \
	           exit 1; }; \
	  done; \
	done
	$(CC) $(CFLAGS) pieces.c $(CHECKED)/libz.a -o $(OUT)/pieces

trial: programs
	python3 -B trial.py --inputs $(RAW_GIVEN) --zlib $(OUT)/pieces \
	    --model $(OUT)/model --out $(OUT) --share $(SHARE)
	python3 -B ztrial.py --inputs $(ZLIB_GIVEN) --headers $(HEADERS) \
	    --zlib $(OUT)/pieces --model $(OUT)/model --out $(OUT) \
	    --share $(ZSHARE)

trial-all: programs
	python3 -B trial.py --inputs $(RAW_GIVEN) --zlib $(OUT)/pieces \
	    --model $(OUT)/model --out $(OUT)/all
	python3 -B ztrial.py --inputs $(ZLIB_GIVEN) --headers $(HEADERS) \
	    --zlib $(OUT)/pieces --model $(OUT)/model --out $(OUT)/all

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
	rm -rf wrong
