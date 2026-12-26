# Two calls of inflate.  Step 3 of Milestone 4.  Needs the pinned
# toolchain, including VST, and the patched zlib tree: run `make check`
# at the top of the repository first.
#
#   make        prove one contract for inflate, with its jumps removed
#               and its structure copies split, that takes up the first
#               five bytes of a stored block wherever an earlier call
#               left them; translate client.c, which is inflate.c with
#               two callers after it; compute that its inflate is
#               zlib's; prove the caller of two calls and the caller of
#               a call a byte against that one contract; check that four
#               wrong callers fail; check the axioms; and compare what
#               pristine zlib holds between calls with what the contract
#               says
#   make wrong  the four wrong callers alone
#   make wrong-piece
#               twelve wrong versions of the contract and of the state
#               between calls.  Each takes up to eleven minutes to
#               fail, so they are not part of `make`.
#   make held   the comparison with pristine zlib alone
#   make clean  remove build products
#
# This builds ../lengths first, which builds ../headerbits,
# ../needbits, ../inflatestep, ../structcopies and ../forwardjumps.  The
# rules, the tactics and the facts about bits are taken from there.
# Called from the top of the repository, as `make full` does, this is
# given DEPS_BUILT=1 and builds only its own files.
#
# `make held` reads the source of pristine zlib 1.4, which
# `make differential` puts at the top of the repository.  `make full`
# runs that before the spikes.  Called by itself, run
# `make differential` at the top first.  It builds zlib from that
# source unchanged, with the address and undefined-behaviour checkers,
# and stops if zlib's own code for inflate does not hold both.
#
# client_clight.v is made by clightgen and is not kept in the
# repository.  The wrong versions are made by wrong.py under wrong/,
# each by one change to a file that is kept, and are not kept either.
# The program of `make held` goes to build/twocalls.  This is
# exploratory and not part of `make check`.

ROOT     := ../..
PATCHED  := $(ROOT)/build/zlib-patched
PRISTINE := $(ROOT)/build/zlib-pristine
OUT      := $(ROOT)/build/twocalls
CHECKED  := $(OUT)/zlib-checked
CHECKERS := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all
# What the program with a difference planted on purpose has to end with.
PLANTED_ENDS := held: ERROR 122880 differences in 92160 calls
include $(ROOT)/proofs/zlib.mk
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q ../inflatestep "" -Q ../needbits "" -Q ../headerbits "" \
         -Q ../lengths "" -Q . ""
FILES := Held PieceSpec PieceProof client_clight Feed FeedEach
CFLAGS := $(CHECKERS) -Wall -Wextra -Werror -I $(CHECKED)
WRONG_JOBS ?= 4

.PHONY: all wrong wrong-piece held clean
all: client_clight.v
ifndef DEPS_BUILT
	$(MAKE) -C ../lengths
endif
	python3 -B $(ROOT)/tools/compile_each.py --flags '$(FLAGS)' $(FILES)
	$(MAKE) wrong
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .
	$(MAKE) held

client_clight.v: client.c $(PATCHED)/inflate.c
	clightgen -normalize -I $(PATCHED) $(ZLIB_DEFINES) client.c \
	  -o client_clight.v

# Each wrong version has to fail, at the place and with the error that
# wrong.py names for it.
wrong:
	python3 -B wrong.py --flags '$(FLAGS)' callers

wrong-piece:
	python3 -B wrong.py --flags '$(FLAGS)' --jobs $(WRONG_JOBS) piece

# zlib as it is built, run on every way of cutting the five bytes.  The
# program built with a difference planted on purpose has to run to its
# end and report the differences that were planted, and no others: its
# answer 1, a difference in `bits` and in `data_type`, and the count of
# all of them.  A crash, or a report from a checker, is not a catch.
held:
	@test -f $(PRISTINE)/inflate.c \
	  || { echo "twocalls: ERROR pristine zlib is not there; run 'make differential' at the top first"; \
	       exit 1; }
	@mkdir -p $(OUT)
	rm -rf $(CHECKED)
	cp -R $(PRISTINE) $(CHECKED)
	cd $(CHECKED) && CFLAGS='$(CHECKERS)' ./configure --static \
	    > configure.log 2>&1 || { cat configure.log; exit 1; }
	cd $(CHECKED) && env -u MAKEFLAGS make libz.a > make.log 2>&1 \
	  || { tail -n 20 make.log; exit 1; }
	@for o in inflate inffast inftrees; do \
	  for c in __asan_ __ubsan_; do \
	    nm $(CHECKED)/$$o.o | grep -q $$c \
	      || { echo "twocalls: ERROR $$o.o of zlib was built without $$c"; \
	           exit 1; }; \
	  done; \
	done
	$(CC) $(CFLAGS) held.c $(CHECKED)/libz.a -o $(OUT)/held
	$(CC) $(CFLAGS) -DPLANTED held.c $(CHECKED)/libz.a -o $(OUT)/held-planted
	$(OUT)/held
	@$(OUT)/held-planted > $(OUT)/held-planted.txt 2> $(OUT)/held-planted.err; \
	  answer=$$?; \
	  if test $$answer -ne 1 || test -s $(OUT)/held-planted.err \
	     || ! grep -q '^DIFFERS: bits is ' $(OUT)/held-planted.txt \
	     || ! grep -q '^DIFFERS: data_type is ' $(OUT)/held-planted.txt \
	     || ! grep -q -x -F '$(PLANTED_ENDS)' $(OUT)/held-planted.txt \
	     || test "$$(grep -c '^DIFFERS: ' $(OUT)/held-planted.txt)" \
	          != "$$(grep -c -E '^DIFFERS: (bits|data_type) is ' $(OUT)/held-planted.txt)"; then \
	    echo "held: ERROR the planted difference was not caught as planted (answer $$answer)"; \
	    tail -n 5 $(OUT)/held-planted.txt $(OUT)/held-planted.err; exit 1; \
	  else echo "held: the planted difference is caught, and nothing else"; fi

clean:
	rm -rf wrong
	rm -f *.vo *.vok *.vos *.glob .*.aux client_clight.v
