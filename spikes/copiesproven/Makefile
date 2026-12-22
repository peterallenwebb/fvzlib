# The split of structure copies, proven: a small program taken through
# the theorem, and the real functions held to it.  Needs the pinned
# toolchain, including VST, and the patched zlib tree: run `make check`
# at the top of the repository first.
#
#   make        translate copy.c; verify the program with its copies
#               split in VST and carry that to the program as written;
#               check that inflate, inflateBack and inflate_table pass
#               the checks of the split that is proven, and that it
#               gives the functions the spikes use; apply both
#               transformations to the whole of inflate.c; and check
#               the axioms
#   make clean  remove build products
#
# The theorem is in ../../proofs/lib: Copies.v, CopiesSound.v and
# Reach.v.  The real functions are those ../forwardjumps translates and
# ../structcopies splits.  This builds ../../proofs/lib and
# ../structcopies first, and what that depends on.  Called from the top
# of the repository, as `make full` does, this is given DEPS_BUILT=1 and
# builds only its own files.
#
# copy_clight.v is made here by clightgen, and is not kept in the
# repository.  This is exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q . "" -Q $(ROOT)/proofs/lib fvzlib.proofs.lib
FILES := copy_clight Join Real

.PHONY: all clean
all: copy_clight.v
ifndef DEPS_BUILT
	$(MAKE) -C $(ROOT)/proofs/lib
	$(MAKE) -C ../structcopies
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' \
	  --also $(ROOT)/audit/execution-axioms.txt .

copy_clight.v: copy.c
	clightgen -normalize copy.c -o copy_clight.v

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux copy_clight.v
