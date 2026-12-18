# A whole stream, in the specification's words.  Needs the pinned
# toolchain, including VST, the specification built, and the patched zlib
# tree: run `make check` at the top of the repository first.
#
#   make        prove that a Deflate stream of the specification whose
#               first block is stored and is the last is five bytes and
#               its data, derive from the contract of ../storedcopy a
#               contract for inflate that says its stream in the
#               specification's words, and check the axioms
#   make clean  remove build products
#
# This builds ../storedcopy first, and what that depends on, and then the
# own files of ../speclink, whose facts about the header byte are used.
# The specification and the record's facts about bits are read from
# spec/format.  Called from the top of the repository, as `make full`
# does, this is given DEPS_BUILT=1 and builds only its own files.
# This is exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q $(ROOT)/spec/format fvzlib.format \
         -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q ../inflatestep "" -Q ../needbits "" -Q ../headerbits "" \
         -Q ../speclink "" -Q ../lengths "" -Q ../storedcopy "" -Q . ""
FILES := StoredStream WholeStream

.PHONY: all clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C ../storedcopy
	$(MAKE) -C ../speclink DEPS_BUILT=1
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
