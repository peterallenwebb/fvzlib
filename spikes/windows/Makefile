# The function of step 4 with a window smaller than 32K, and a trial of
# it against pristine zlib at every window.  An exploration for step 4
# of Milestone 4.  Needs the pinned toolchain.  It uses no VST: nothing
# here is about zlib's C.
#
#   make         compile the proofs and the kept runs; check that the
#                wrong versions fail; check the axioms; and run the
#                function against pristine zlib, call by call, on one
#                input in twenty-four
#   make wrong   the wrong versions, alone
#   make trial   the trial on one input in twenty-four, alone
#   make trial-all
#                the trial on every input.  It takes most of an hour, so
#                it is not part of `make`.
#   make clean   remove build products
#
# This reads the built files of spec/format and spec/api, and of one
# other spike: ../shortread, whose function this one is built over.
# It reads two things that `make differential` makes at the top of the
# repository: the source of pristine zlib 1.4, and the inputs of the
# differential test as it gave them.  `make full` runs that before the
# spikes.  Called by itself, run `make differential` at the top first.
#
# zlib is built here, from that source unchanged, with the address and
# undefined-behaviour checkers, and the build is refused if zlib's own
# code for inflate does not hold both.
#
# The programs, the inputs made and what the trial prints go to
# build/windows.  This is exploratory and not part of `make check`.

ROOT     := ../..
WORK     := $(ROOT)/build/differential
PRISTINE := $(ROOT)/build/zlib-pristine
OUT      := $(ROOT)/build/windows
CHECKED  := $(OUT)/zlib-checked
CHECKERS := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all
RAW_GIVEN  := $(firstword $(sort $(wildcard $(WORK)/given/*.deflate_cases.plain.txt)))
ZLIB_GIVEN := $(firstword $(sort $(wildcard $(WORK)/given/*.zlib_cases.plain.txt)))
CFLAGS := $(CHECKERS) -Wall -Wextra -Werror -I $(CHECKED)
FLAGS := -Q . "" -Q ../shortread "" \
         -Q $(ROOT)/spec/format fvzlib.format \
         -Q $(ROOT)/spec/api fvzlib.api
# The same, for a file compiled in another directory.
HERE  := $(CURDIR)
AWAY  := -Q $(HERE) "" -Q $(HERE)/../shortread "" \
         -Q $(HERE)/$(ROOT)/spec/format fvzlib.format \
         -Q $(HERE)/$(ROOT)/spec/api fvzlib.api
FILES := Window WindowFast WindowCall WindowZ WindowSound WindowRuns

# One input in this many is used by `make trial`.
SHARE := 24

.PHONY: all needs wrong programs trial trial-all clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C ../shortread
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
	    && test -n "$(ZLIB_GIVEN)" \
	  || { echo "windows: ERROR pristine zlib or the inputs of the differential test are not there; run 'make differential' at the top first"; \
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
	cd $(OUT)/extract && ocamlfind ocamlopt -w -a -c wpieces.mli wpieces.ml
	cd $(OUT)/extract && ocamlfind ocamlopt wpieces.cmx driver.ml -o ../model 2>&1 \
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
	      || { echo "windows: ERROR $$o.o of zlib was built without $$c"; \
	           exit 1; }; \
	  done; \
	done
	$(CC) $(CFLAGS) pieces.c $(CHECKED)/libz.a -o $(OUT)/pieces
	$(CC) $(CFLAGS) made.c $(CHECKED)/libz.a -o $(OUT)/made
	python3 -B craft.py > $(OUT)/crafted.txt
	$(OUT)/made raw > $(OUT)/made-raw.txt
	$(OUT)/made zlib > $(OUT)/made-zlib.txt

TRIAL := python3 -B trial.py --zlib $(OUT)/pieces --model $(OUT)/model \
	    --crafted $(OUT)/crafted.txt --made-raw $(OUT)/made-raw.txt \
	    --made-zlib $(OUT)/made-zlib.txt --given-raw $(RAW_GIVEN) \
	    --given-zlib $(ZLIB_GIVEN)

trial: programs
	$(TRIAL) --out $(OUT) --share $(SHARE) --given-share 400

trial-all: programs
	$(TRIAL) --out $(OUT)/all

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
	rm -rf wrong
