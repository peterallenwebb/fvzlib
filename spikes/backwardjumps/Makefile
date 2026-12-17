# Backward jumps spike.  Needs the pinned toolchain, including VST, and
# the patched zlib tree: run `make check` at the top of the repository
# first.
#
#   make        make the two backward jumps of inflate_fast into loops,
#               prove one contract for the result, try the same script
#               on the function as it is, and check the axioms
#   make clean  remove build products
#
# This builds ../forwardjumps first.  The translated zlib and the counting
# functions are taken from there, and GotoElim.v from ../transfer.
# Called from the top of the repository, as `make full` does, this is
# given DEPS_BUILT=1 and builds only its own files: ../forwardjumps was
# built just before.  This is exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q . ""
FILES := Loopify LoopsMade FastLink AsItIs

.PHONY: all clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C ../forwardjumps
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
