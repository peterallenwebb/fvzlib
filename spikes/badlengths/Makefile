# A stored block whose lengths do not agree.  Needs the pinned toolchain,
# including VST, the specification built, and the patched zlib tree: run
# `make check` at the top of the repository first.
#
#   make        prove a contract for inflate with its jumps removed and
#               its structure copies split, where it reads the header of
#               a stored block and four bytes whose two numbers do not
#               add up to 65535 and answers Z_DATA_ERROR; prove that such
#               bytes are no Deflate stream of the specification; say
#               both in one contract; and check the axioms
#   make clean  remove build products
#
# This builds ../specstream first, which builds ../storedcopy, ../lengths
# and what they depend on, and ../speclink.  The rules, the tactics and
# the facts about the lengths are taken from ../lengths and before, the
# header byte's two wordings from ../speclink, and two facts about bits
# from ../specstream.  The specification is read from spec/format.
# Called from the top of the repository, as `make full` does, this is
# given DEPS_BUILT=1 and builds only its own files.
# This is exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q $(ROOT)/spec/format fvzlib.format \
         -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q ../inflatestep "" -Q ../needbits "" -Q ../headerbits "" \
         -Q ../speclink "" -Q ../lengths "" -Q ../specstream "" -Q . ""
FILES := WrongLengths NoStream Refused

.PHONY: all clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C ../specstream
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
