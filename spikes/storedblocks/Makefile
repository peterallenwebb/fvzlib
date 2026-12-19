# A stream of several stored blocks.  Needs the pinned toolchain,
# including VST, and the patched zlib tree: run `make check` at the top of
# the repository first.
#
#   make        prove a contract for inflate with its jumps removed and
#               its structure copies split, where it decodes a raw stream
#               of any number of stored blocks and writes their data, by
#               an invariant for the loop of the function, and check the
#               axioms
#   make clean  remove build products
#
# This builds ../storedcopy first, and what that depends on.  The
# contract for memcpy, the rules, the tactics and the facts are taken
# from there.  Called from the top of the repository, as `make full`
# does, this is given DEPS_BUILT=1 and builds only its own files:
# ../storedcopy was built before.  This is exploratory and not part of
# `make check`.

ROOT  := ../..
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q ../inflatestep "" -Q ../needbits "" -Q ../headerbits "" \
         -Q ../lengths "" -Q ../storedcopy "" -Q . ""
FILES := Blocks StoredBlocks

.PHONY: all clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C ../storedcopy
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
