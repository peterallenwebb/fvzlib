# A dictionary: the whole call of spikes/wholecall written again over a
# state that can hold a dictionary, with inflateSetDictionary.  The
# rules for a dictionary, tried against pristine zlib.  A trial of the
# function against pristine zlib, script by script.  And proofs: that
# with no dictionary set the function is the whole call, call for call;
# each rule that holds by the function's text, said of it; that the
# data of a stream with a dictionary before it is what the trusted
# relation for a series of blocks gives with it before them; and that
# the bytes the calls answer that they used are a whole stream with
# its dictionary, by a draft of what that is.  An exploration for step 7 of
# Milestone 4.  Needs the pinned toolchain.
# It uses no VST: nothing here is about zlib's C.
#
#   make         compile the proofs; check that the wrong versions fail;
#                check the axioms; and run the two trials without the
#                longest data and dictionaries: the rules against
#                pristine zlib, with the wrong rules that the check has
#                to break on; the rules for a call after a dictionary,
#                likewise; and the function against pristine zlib on
#                one script in eight, with the wrong versions that the
#                trial has to tell from zlib
#   make wrong   the wrong versions that have to stop a proof, alone
#   make trial   the two trials as `make` runs them, alone
#   make trial-all
#                the two trials on every script.  They take some
#                minutes, so they are not part of `make`.
#   make clean   remove build products
#
# This reads the built files of spec/format and spec/api, and of three
# other spikes: ../wholecall, whose function this one writes again;
# ../shortread, whose function is under both; and ../streamobligations,
# in whose words they answer.
# It reads one thing that `make differential` makes at the top of the
# repository: the source of pristine zlib 1.4.  `make full` runs that
# before the spikes.  Called by itself, run `make differential` at the
# top first.
#
# zlib is built here, from that source unchanged, with the address and
# undefined-behaviour checkers, and the build is refused if zlib's own
# code for inflate does not hold both.
#
# The streams of the scripts are made here at each build, the same each
# time, with the zlib of the toolchain's Python as the compressor.
#
# The programs go to build/dictionary.  This is exploratory and not
# part of `make check`.

ROOT     := ../..
PRISTINE := $(ROOT)/build/zlib-pristine
OUT      := $(ROOT)/build/dictionary
CHECKED  := $(OUT)/zlib-checked
CHECKERS := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all
CFLAGS := $(CHECKERS) -Wall -Wextra -Werror -I $(CHECKED)
FLAGS := -Q . "" -Q ../wholecall "" -Q ../shortread "" \
         -Q ../streamobligations "" \
         -Q $(ROOT)/spec/format fvzlib.format \
         -Q $(ROOT)/spec/api fvzlib.api
# The same without this directory, for a file compiled in another one.
HERE  := $(CURDIR)
DEPS  := -Q $(HERE)/../wholecall "" -Q $(HERE)/../shortread "" \
         -Q $(HERE)/../streamobligations "" \
         -Q $(HERE)/$(ROOT)/spec/format fvzlib.format \
         -Q $(HERE)/$(ROOT)/spec/api fvzlib.api
AWAY  := -Q $(HERE) "" $(DEPS)
FILES := DWhole DWholeSame DRules DHistory DData DStream DAnswers DBytes \
         DStored DAsBlocks DOfRuns DOfZlib DExact DExample DObligations \
         DObligationsRuns DBounds DMeets DRawObligations DRawMeets DRawRuns \
         DLife DLifeMeets DKeptBack DKeptBackRaw KeptBackPlain \
         KeptBackWordings KeptBackRules DReserved DDelivers DLoop DExpands \
         DCaller DLifeObliged

# One script in this many is used by `make trial`.
SHARE := 8

# The rules that rules.py can make wrong, by name.
WRONG_RULES := adler-with-dictionary last-dictionary-only wrong-is-final \
               header-window

# The rules that after.py can make wrong, by name.
WRONG_AFTER := stops-short the-end-takes-what-follows a-wrong-check-ends \
               raw-stops-short raw-the-end-takes-what-follows \
               raw-no-window-asked the-header-not-counted \
               adler-with-the-dictionary raw-the-dictionary-counted \
               a-short-check-is-refused a-wrong-check-needs-no-room \
               writes-with-no-room raw-writes-with-no-room \
               unread-settled-a-byte-earlier raw-unread-nothing-waits

# The rules that reserved.py can make wrong, by name, and the changes
# it can make to zlib's answers.
WRONG_RESERVED := before-the-dictionary one-byte-more asks-for-memory
WRONG_RESERVED_ANSWERS := returns-ok uses-one-more writes-a-byte \
                          asks-for-memory
# The ways reserved.py can spoil zlib's rows: each has to be reported
# as not the trial's, apart from a rule that fails.
SPOILED_RESERVED := a-call-dropped a-stray-byte the-dictionary-refused \
                    an-answer-twice

# The rules that life.py can make wrong, by name.
WRONG_LIFE := only-inflate-asks the-window-is-kept state-first

# The rules that held.py can make wrong, by name.
WRONG_HELD := one-block-further stored-one-byte-more finish-drains-all \
              a-byte-earlier

# The rules that free.py can make wrong, by name.
WRONG_FREE := a-dictionary-brings-it-back the-dictionary-is-counted \
              a-second-window free-asks-for-memory

# The rules that loop.py can make wrong, by name, and the changes it
# can make to zlib's answers.
WRONG_LOOP := ok-uses-a-byte ok-writes-a-byte the-request-after-the-header \
              calls-within-the-bytes the-dictionary-is-used
WRONG_LOOP_ANSWERS := an-idle-call stops-short a-byte-of-data \
                      a-byte-further the-request-late \
                      the-dictionary-refused one-call-too-many
# What loop.py can do to the function's rows, by name: the trial has to
# stop at each, since a row that is not there is not compared.
SPOILED_ROWS := no-rows the-last-row-missing a-row-more \
                two-rows-in-the-other-order a-row-under-another-name

# The wrong versions of the function that dvariants.py builds, by name.
VARIANTS := the-dictionary-in-the-check only-the-last-dictionary \
            any-dictionary-taken a-wrong-dictionary-is-final \
            the-window-not-asked-for the-dictionary-backwards \
            a-refusal-forgotten a-zlib-stream-takes-one-at-any-time \
            a-raw-dictionary-not-kept the-request-stays \
            a-dead-stream-takes-one a-failed-raw-stream-answers-nothing \
            data-that-waits-is-not-looked-at
WRONGS := $(foreach v,$(VARIANTS),--wrong $(v)=$(OUT)/variants/$(v)/dmodel)

.PHONY: all needs wrong programs trial trial-all clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C ../wholecall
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
	@test -f $(PRISTINE)/inflate.c \
	  || { echo "dictionary: ERROR pristine zlib is not there; run 'make differential' at the top first"; \
	       exit 1; }
	@mkdir -p $(OUT)

# ExtractD.v is compiled in the build directory, so that the OCaml it
# writes is not left among the sources.  What Rocq wrote is compiled with
# warnings off.  driverd.ml is compiled with the compiler's usual
# warnings, and must draw none.
programs: needs
	rm -rf $(OUT)/extract
	mkdir -p $(OUT)/extract
	cp ExtractD.v driverd.ml $(OUT)/extract
	cd $(OUT)/extract && rocq compile $(AWAY) ExtractD.v
	cd $(OUT)/extract && ocamlfind ocamlopt -w -a -c dwhole.mli dwhole.ml
	cd $(OUT)/extract && ocamlfind ocamlopt dwhole.cmx driverd.ml -o ../dmodel 2>&1 \
	  | { ! grep . ; }
	python3 -B dvariants.py --flags '$(DEPS)' --out $(OUT)
	rm -rf $(CHECKED)
	cp -R $(PRISTINE) $(CHECKED)
	cd $(CHECKED) && CFLAGS='$(CHECKERS)' ./configure --static \
	    > configure.log 2>&1 || { cat configure.log; exit 1; }
	cd $(CHECKED) && env -u MAKEFLAGS make libz.a > make.log 2>&1 \
	  || { tail -n 20 make.log; exit 1; }
	@for o in inflate inffast inftrees; do \
	  for c in __asan_ __ubsan_; do \
	    nm $(CHECKED)/$$o.o | grep -q $$c \
	      || { echo "dictionary: ERROR $$o.o of zlib was built without $$c"; \
	           exit 1; }; \
	  done; \
	done
	$(CC) $(CFLAGS) dictcalls.c $(CHECKED)/libz.a -o $(OUT)/dictcalls

RULES := python3 -B rules.py --zlib $(OUT)/dictcalls

# The rules for a call after a dictionary is taken, against pristine
# zlib: all of it each time, since it takes seconds.
AFTER := python3 -B after.py --zlib $(OUT)/dictcalls

# What inflateEnd gives back, against pristine zlib.
LIFE := python3 -B life.py --zlib $(OUT)/dictcalls

# The two rules for data that may not be kept back, and draining for
# every flush value.  Against pristine zlib.
HELD := python3 -B held.py --zlib $(OUT)/dictcalls

# The rules of a raw stream after a dictionary given at another time
# than the start.  Against pristine zlib.
FREE := python3 -B free.py --zlib $(OUT)/dictcalls

# A first block of the reserved type after a dictionary: rule 27
# there.  Against pristine zlib.
RESERVED := python3 -B reserved.py --zlib $(OUT)/dictcalls
RESERVED_BOTH := $(RESERVED) --model $(OUT)/dmodel

# zlib's answers changed by hand: each trial has to refuse them.
PROBES := python3 -B probes.py --zlib $(OUT)/dictcalls

# Three wordings of such a rule that are false of zlib, by streams made
# by hand.  Against pristine zlib.
WORDINGS := python3 -B wordings.py --zlib $(OUT)/dictcalls

# A caller's loop with a dictionary, on pristine zlib and on the
# function written out from Rocq.
LOOP := python3 -B loop.py --zlib $(OUT)/dictcalls --model $(OUT)/dmodel

DTRIAL := python3 -B dtrial.py --zlib $(OUT)/dictcalls --model $(OUT)/dmodel \
	    $(WRONGS)

trial: programs
	$(RULES) --small
	@for w in $(WRONG_RULES); do \
	  $(RULES) --small --wrong-rule $$w || exit 1; \
	done
	$(AFTER)
	@for w in $(WRONG_AFTER); do \
	  $(AFTER) --wrong-rule $$w || exit 1; \
	done
	$(LIFE)
	@for w in $(WRONG_LIFE); do \
	  $(LIFE) --wrong-rule $$w || exit 1; \
	done
	$(HELD)
	@for w in $(WRONG_HELD); do \
	  $(HELD) --wrong-rule $$w || exit 1; \
	done
	$(FREE)
	@for w in $(WRONG_FREE); do \
	  $(FREE) --wrong-rule $$w || exit 1; \
	done
	$(RESERVED_BOTH)
	@for w in $(WRONG_RESERVED); do \
	  $(RESERVED) --wrong-rule $$w || exit 1; \
	done
	@for w in $(WRONG_RESERVED_ANSWERS); do \
	  $(RESERVED) --wrong-answer $$w || exit 1; \
	done
	@for w in $(SPOILED_RESERVED); do \
	  $(RESERVED) --spoiled $$w || exit 1; \
	done
	$(PROBES)
	$(WORDINGS)
	$(WORDINGS) --wrong-rule the-wordings-hold
	$(LOOP) --small
	@for w in $(WRONG_LOOP); do \
	  $(LOOP) --small --wrong-rule $$w || exit 1; \
	done
	@for w in $(WRONG_LOOP_ANSWERS); do \
	  $(LOOP) --small --wrong-answer $$w || exit 1; \
	done
	@for w in $(SPOILED_ROWS); do \
	  $(LOOP) --small --spoiled-rows $$w || exit 1; \
	done
	$(DTRIAL) --small --share $(SHARE) --stops 23

trial-all: programs
	$(RULES)
	@for w in $(WRONG_RULES); do \
	  $(RULES) --wrong-rule $$w || exit 1; \
	done
	$(AFTER)
	@for w in $(WRONG_AFTER); do \
	  $(AFTER) --wrong-rule $$w || exit 1; \
	done
	$(LIFE)
	@for w in $(WRONG_LIFE); do \
	  $(LIFE) --wrong-rule $$w || exit 1; \
	done
	$(HELD)
	@for w in $(WRONG_HELD); do \
	  $(HELD) --wrong-rule $$w || exit 1; \
	done
	$(FREE)
	@for w in $(WRONG_FREE); do \
	  $(FREE) --wrong-rule $$w || exit 1; \
	done
	$(RESERVED_BOTH)
	@for w in $(WRONG_RESERVED); do \
	  $(RESERVED) --wrong-rule $$w || exit 1; \
	done
	@for w in $(WRONG_RESERVED_ANSWERS); do \
	  $(RESERVED) --wrong-answer $$w || exit 1; \
	done
	@for w in $(SPOILED_RESERVED); do \
	  $(RESERVED) --spoiled $$w || exit 1; \
	done
	$(PROBES)
	$(WORDINGS)
	$(WORDINGS) --wrong-rule the-wordings-hold
	$(LOOP)
	@for w in $(WRONG_LOOP); do \
	  $(LOOP) --wrong-rule $$w || exit 1; \
	done
	@for w in $(WRONG_LOOP_ANSWERS); do \
	  $(LOOP) --wrong-answer $$w || exit 1; \
	done
	@for w in $(SPOILED_ROWS); do \
	  $(LOOP) --small --spoiled-rows $$w || exit 1; \
	done
	$(DTRIAL) --stops 124

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
	rm -rf wrong
