# The obligations of a caller of inflate, and a second relation for
# uncompress, as drafts in Rocq, with what follows from them.  Step 2 of
# Milestone 4.  Needs the pinned toolchain.  It uses no VST: nothing here
# is about zlib's C.
#
#   make         write the runs of zlib out as Rocq; compile the drafts
#                to be trusted, the proofs about a caller's loop and the
#                loop of uncompr.c, and the proofs that the runs of zlib
#                meet the obligations; check that the runs that are wrong
#                on purpose fail them; check the axioms; and try every
#                rule against pristine zlib
#   make runs    run cases.c against pristine zlib and write CaseRuns.v
#   make wrong   the runs that are wrong on purpose, alone
#   make trials  the trial of the rules against pristine zlib, alone
#   make clean   remove build products
#
# This reads two things that `make differential` makes at the top of the
# repository: pristine zlib 1.4 built as a library, and the inputs of
# the differential test as it gave them.  `make full` runs that before
# the spikes.  Called by itself, run `make differential` at the top
# first.  It reads the built files of spec/format and spec/api, and no
# other spike.
#
# CaseRuns.v is written by cases.c and is not kept in the repository.
# The programs and what the trials print go to build/streamobligations.
# This is exploratory and not part of `make check`.

ROOT     := ../..
WORK     := $(ROOT)/build/differential
PRISTINE := $(WORK)/pristine
OUT      := $(ROOT)/build/streamobligations
# The inputs of the differential test, each stream whole on a line: the
# zlib streams and the raw Deflate streams.
ZLIB_GIVEN := $(firstword $(sort $(wildcard $(WORK)/given/*.zlib_cases.plain.txt)))
RAW_GIVEN  := $(firstword $(sort $(wildcard $(WORK)/given/*.deflate_cases.plain.txt)))
CFLAGS := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all \
          -Wall -Wextra -Werror -I $(PRISTINE)
FLAGS := -Q . "" -Q $(ROOT)/spec/format fvzlib.format \
         -Q $(ROOT)/spec/api fvzlib.api
FILES := InflateStream InflateLoop CaseRuns CaseFacts Cases Uncompress2 \
         Uncompress2Calls UncompressPattern

.PHONY: all needs runs wrong trials clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C $(ROOT)
endif
	$(MAKE) runs
	python3 -B $(ROOT)/tools/compile_each.py --flags '$(FLAGS)' $(FILES)
	$(MAKE) wrong
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .
	$(MAKE) trials

needs:
	@test -f $(PRISTINE)/libz.a && test -n "$(ZLIB_GIVEN)" \
	    && test -n "$(RAW_GIVEN)" \
	  || { echo "streamobligations: ERROR pristine zlib or the inputs of the differential test are not built; run 'make differential' at the top first"; \
	       exit 1; }
	@mkdir -p $(OUT)

# What zlib did, written out by a program and not by hand.
runs: needs
	$(CC) $(CFLAGS) cases.c $(PRISTINE)/libz.a -o $(OUT)/cases
	$(OUT)/cases > $(OUT)/CaseRuns.v
	cp $(OUT)/CaseRuns.v CaseRuns.v

# Each theorem of WrongDecoders.v says that a run which is wrong on
# purpose does not meet the obligations.  So here the file has to
# compile.
wrong:
	python3 -B $(ROOT)/tools/compile_each.py --flags '$(FLAGS)' WrongDecoders

# $(1) is windowBits, $(2) the inputs, $(3) where the output goes.
define trial
	@$(OUT)/trials $(1) < $(2) > $(3); status=$$?; \
	grep -E '^ *BROKEN|^BROKE|^NOT TRIED|^windowBits|^for information' $(3); \
	if [ $$status -ne 0 ]; then \
	  echo "trials: ERROR a rule broke, was not tried, or the program failed: see $(3)"; \
	  exit 1; fi
endef

trials: needs
	$(CC) $(CFLAGS) trials.c $(PRISTINE)/libz.a -o $(OUT)/trials
	$(call trial,15,$(ZLIB_GIVEN),$(OUT)/trials-zlib.txt)
	$(call trial,-15,$(RAW_GIVEN),$(OUT)/trials-raw.txt)
	@awk '/^holds/ { n += $$NF } END { \
	  printf "trials: %d checks, none broken\n", n }' \
	  $(OUT)/trials-zlib.txt $(OUT)/trials-raw.txt

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux CaseRuns.v
