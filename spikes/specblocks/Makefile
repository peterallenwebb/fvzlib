# A stream of stored blocks, in the specification's words.  Needs the
# pinned toolchain, including VST, the specification built, and the
# patched zlib tree: run `make check` at the top of the repository first.
#
#   make        prove that the bytes of a list of stored blocks are a
#               Deflate stream of the specification and stand for the
#               data of the blocks, derive from the contract of
#               ../storedblocks a contract for inflate that says its
#               stream in the specification's words, and check the axioms
#   make clean  remove build products
#
# This builds ../storedblocks first, and what that depends on, and then
# the own files of ../speclink and ../specstream, whose facts about a
# header byte and about two bytes as a number of 16 bits are used.  The
# specification and the record's facts are read from spec/format.  Called
# from the top of the repository, as `make full` does, this is given
# DEPS_BUILT=1 and builds only its own files.
# This is exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q $(ROOT)/spec/format fvzlib.format \
         -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q ../inflatestep "" -Q ../needbits "" -Q ../headerbits "" \
         -Q ../speclink "" -Q ../lengths "" -Q ../storedcopy "" \
         -Q ../specstream "" -Q ../storedblocks "" -Q . ""
FILES := BlocksStream WholeBlocks

.PHONY: all clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C ../storedblocks
	$(MAKE) -C ../speclink DEPS_BUILT=1
	$(MAKE) -C ../specstream DEPS_BUILT=1
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
