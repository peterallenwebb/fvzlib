# Structure copies spike.  Needs the pinned toolchain, including VST, and
# the patched zlib tree: run `make check` at the top of the repository
# first.
#
#   make        split the structure copies of the three functions that
#               have them, try VST's start on each, prove one contract
#               for inflate_table, and check the axioms
#   make clean  remove build products
#
# This builds ../forwardjumps first.  The translated zlib, the removal of
# jumps and the counting functions are taken from there, and GotoElim.v
# from ../transfer.  This is exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q . ""
FILES := Split SplitMade SplitStart TableZero

.PHONY: all clean
all:
	$(MAKE) -C ../forwardjumps
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
