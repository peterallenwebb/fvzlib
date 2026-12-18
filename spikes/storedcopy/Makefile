# A stored block, copied to the output.  Needs the pinned toolchain,
# including VST, and the patched zlib tree: run `make check` at the top of
# the repository first.
#
#   make        prove a contract for inflate with its jumps removed and
#               its structure copies split, where it decodes a raw stream
#               that is one stored block and writes the data to the
#               output, on a contract for memcpy that is assumed, and
#               check the axioms
#   make clean  remove build products
#
# This builds ../lengths first, which builds ../headerbits, ../needbits,
# ../inflatestep, ../structcopies and ../forwardjumps.  The rules, the
# tactics and the facts about bits are taken from there.  Called from the
# top of the repository, as `make full` does, this is given DEPS_BUILT=1
# and builds only its own files: ../lengths was built just before.
# This is exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q ../inflatestep "" -Q ../needbits "" -Q ../headerbits "" \
         -Q ../lengths "" -Q . ""
FILES := Arrays Memcpy StoredCopy

.PHONY: all clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C ../lengths
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
