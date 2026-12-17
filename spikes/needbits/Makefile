# Reading input inside inflate.  Needs the pinned toolchain, including
# VST, and the patched zlib tree: run `make check` at the top of the
# repository first.
#
#   make        prove two contracts for inflate with its jumps removed
#               and its structure copies split, on paths through the
#               macro NEEDBITS, and check the axioms
#   make clean  remove build products
#
# This builds ../inflatestep first, which builds ../structcopies and
# ../forwardjumps.  The steps and the contract for inflateStateCheck are
# taken from there.  Called from the top of the repository, as `make
# full` does, this is given DEPS_BUILT=1 and builds only its own files:
# ../inflatestep was built just before.  This is exploratory and not
# part of `make check`.

ROOT  := ../..
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q ../inflatestep "" -Q . ""
FILES := Returning NoInput StoredHeader

.PHONY: all clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C ../inflatestep
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
