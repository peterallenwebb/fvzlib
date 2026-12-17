# First steps inside inflate.  Needs the pinned toolchain, including VST,
# and the patched zlib tree: run `make check` at the top of the
# repository first.
#
#   make        prove a contract for inflateStateCheck as it is, and two
#               contracts for inflate with its jumps removed and its
#               structure copies split, and check the axioms
#   make clean  remove build products
#
# This builds ../structcopies first, which builds ../forwardjumps.  The
# translated zlib and the two transformations are taken from there.
# Called from the top of the repository, as `make full` does, this is
# given DEPS_BUILT=1 and builds only its own files: ../structcopies was
# built just before.  This is exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" -Q . ""
FILES := Steps Contracts EndState LastBlock

.PHONY: all clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C ../structcopies
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
