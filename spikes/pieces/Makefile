# The proof of inflate checked in pieces.  Needs the pinned toolchain,
# including VST, and the patched zlib tree: run `make check` at the top
# of the repository first.
#
#   make        take the cases of inflate's switch and its cleanup code
#               out of the function; prove a lemma for each of nine
#               cases and for the cleanup code; prove the contract of
#               ../storedblocks from them, once with the places of the
#               loop inside the proof and once with each place a lemma;
#               prove a contract for lengths that do not agree the
#               second way; take out the largest case, the one that
#               reads the code lengths, and prove a lemma for each of
#               two paths through it; say what each check cost; and
#               check the axioms
#   make clean  remove build products
#
# This builds ../storedblocks and ../badlengths first, and what they
# depend on.  The function, the rules, the tactics, the facts and the
# contract for memcpy are taken from ../storedblocks and before, and one
# fact about the two lengths from ../badlengths.  Called from the top of
# the repository, as `make full` does, this is given DEPS_BUILT=1 and
# builds only its own files.
#
# A file that holds more than 5500 MB fails the build: that is the
# limit the question of this spike sets for one check.
# This is exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q ../inflatestep "" -Q ../needbits "" -Q ../headerbits "" \
         -Q ../lengths "" -Q ../storedcopy "" -Q ../storedblocks "" \
         -Q ../badlengths "" -Q . ""
FILES := Pieces State \
         CaseType CaseTypedo CaseStored CaseStoredBad CaseCopy CaseCheck \
         Cleanup \
         JoinInside \
         BlocksInv BlocksPlace0 BlocksPlace1 BlocksPlace2 BlocksPlace3 \
         BlocksPlace4 JoinBlocks \
         WrongSpec WrongPlace0 WrongPlace1 WrongPlace2 JoinWrong \
         Largest CleanupShort CodelensState CodelensNoInput CodelensNoEnd

.PHONY: all clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C ../storedblocks
	$(MAKE) -C ../badlengths
endif
	python3 -B $(ROOT)/tools/compile_each.py --flags '$(FLAGS)' \
	    --limit-mb 5500 $(FILES)
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
