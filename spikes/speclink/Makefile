# The header of a stored block, in the specification's words.  Needs the
# pinned toolchain, including VST, the specification built, and the
# patched zlib tree: run `make check` at the top of the repository first.
#
#   make        join the condition of ../headerbits on a byte to the
#               specification's bits, restate the contract for inflate
#               in the specification's words, derive it from the one
#               proven there, and check the axioms
#   make clean  remove build products
#
# This builds ../headerbits first, which builds ../needbits,
# ../inflatestep, ../structcopies and ../forwardjumps.  The contract and
# its proof are taken from there, and Deflate.v from spec/format.  Called
# from the top of the repository, as `make full` does, this is given
# DEPS_BUILT=1 and builds only its own files: ../headerbits was built
# just before.  This is exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q $(ROOT)/spec/format fvzlib.format \
         -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q ../inflatestep "" -Q ../needbits "" -Q ../headerbits "" -Q . ""
FILES := HeaderLink StoredBlock

.PHONY: all clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C ../headerbits
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
