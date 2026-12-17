# Any header of a stored block.  Needs the pinned toolchain, including
# VST, and the patched zlib tree: run `make check` at the top of the
# repository first.
#
#   make        prove a contract for inflate with its jumps removed and
#               its structure copies split, where the one byte it reads
#               is any header of a stored block, and check the axioms
#   make clean  remove build products
#
# This builds ../needbits first, which builds ../inflatestep,
# ../structcopies and ../forwardjumps.  The rules and the tactics are
# taken from there.  Called from the top of the repository, as `make
# full` does, this is given DEPS_BUILT=1 and builds only its own files:
# ../needbits was built just before.  This is exploratory and not part
# of `make check`.

ROOT  := ../..
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q ../inflatestep "" -Q ../needbits "" -Q . ""
FILES := Bits StoredHeaders

.PHONY: all clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C ../needbits
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
