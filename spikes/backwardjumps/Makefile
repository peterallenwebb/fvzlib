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
# functions are taken from there, and GotoElim.v from ../transfer.  This
# is exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q . ""
FILES := Loopify LoopsMade FastLink AsItIs

.PHONY: all clean
all:
	$(MAKE) -C ../forwardjumps
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
