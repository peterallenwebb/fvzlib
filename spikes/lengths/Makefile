# The lengths of a stored block.  Needs the pinned toolchain, including
# VST, and the patched zlib tree: run `make check` at the top of the
# repository first.
#
#   make        prove a contract for inflate with its jumps removed and
#               its structure copies split, where it reads the header of
#               a stored block and the four bytes of its lengths, with an
#               invariant for the loop that pulls them, and check the
#               axioms
#   make clean  remove build products
#
# This builds ../headerbits first, which builds ../needbits,
# ../inflatestep, ../structcopies and ../forwardjumps.  The rules, the
# tactics and the facts about bits are taken from there.  Called from the
# top of the repository, as `make full` does, this is given DEPS_BUILT=1
# and builds only its own files: ../headerbits was built just before.
# This is exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q ../inflatestep "" -Q ../needbits "" -Q ../headerbits "" -Q . ""
FILES := LengthBytes Invariant StoredLengths

.PHONY: all clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C ../headerbits
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
