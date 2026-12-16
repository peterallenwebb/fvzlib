# Reading input inside inflate.  Needs the pinned toolchain, including
# VST, and the patched zlib tree: run `make check` at the top of the
# repository first.
#
#   make        prove two contracts for inflate with its jumps removed
#               and its structure copies split, on paths through the
#               macro NEEDBITS, and check the axioms
#   make clean  remove build products
#
# This needs ../inflatestep built, and through it ../structcopies and
# ../forwardjumps.  It builds ../inflatestep only if that has not been
# built: `make full` builds it just before, and building it again takes
# five minutes.  After a change there, build it by hand first.  This is
# exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q ../inflatestep "" -Q . ""
FILES := Returning NoInput StoredHeader

.PHONY: all clean
all:
	test -f ../inflatestep/Contracts.vo || $(MAKE) -C ../inflatestep
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
