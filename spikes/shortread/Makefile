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
#                times, always uses every input.
#   make trial-all
#                the trial on every input.  It takes several minutes, so
#                it is not part of `make`.
#   make clean   remove build products
#
# This reads two things that `make differential` makes at the top of the
# repository: pristine zlib 1.4 built as a library, and the raw Deflate
# inputs of the differential test as it gave them.  `make full` runs that
# before the spikes.  Called by itself, run `make differential` at the
# top first.  It reads the built files of spec/format and spec/api, and
# no other spike.
#
# The programs and what the trial prints go to build/shortread.
# This is exploratory and not part of `make check`.

ROOT     := ../..
WORK     := $(ROOT)/build/differential
PRISTINE := $(WORK)/pristine
OUT      := $(ROOT)/build/shortread
# The raw Deflate inputs of the differential test, each whole on a line.
RAW_GIVEN := $(firstword $(sort $(wildcard $(WORK)/given/*.deflate_cases.plain.txt)))
CFLAGS := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all \
          -Wall -Wextra -Werror -I $(PRISTINE)
FLAGS := -Q . "" -Q $(ROOT)/spec/format fvzlib.format \
         -Q $(ROOT)/spec/api fvzlib.api
# The same, for a file compiled in another directory.
HERE  := $(CURDIR)
AWAY  := -Q $(HERE) "" -Q $(HERE)/$(ROOT)/spec/format fvzlib.format \
         -Q $(HERE)/$(ROOT)/spec/api fvzlib.api
FILES := Resume Items Timing Examples Room RoomEnd Fast RoomProgress \
         RoomPieces FastRoom

# One input in this many is used by `make trial`.
SHARE := 4

.PHONY: all needs wrong programs trial trial-all clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C $(ROOT)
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
	@test -f $(PRISTINE)/libz.a && test -n "$(RAW_GIVEN)" \
	  || { echo "shortread: ERROR pristine zlib or the inputs of the differential test are not built; run 'make differential' at the top first"; \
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
	$(CC) $(CFLAGS) pieces.c $(PRISTINE)/libz.a -o $(OUT)/pieces

trial: programs
	python3 -B trial.py --inputs $(RAW_GIVEN) --zlib $(OUT)/pieces \
	    --model $(OUT)/model --out $(OUT) --share $(SHARE)

trial-all: programs
	python3 -B trial.py --inputs $(RAW_GIVEN) --zlib $(OUT)/pieces \
	    --model $(OUT)/model --out $(OUT)/all

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
	rm -rf wrong
