# The split of a structure copy, where source and destination overlap in
# part.  Needs the pinned toolchain, and the patched zlib tree: run
# `make check` at the top of the repository first.
#
#   make        translate overlap.c; run it, as written and with the
#               copy split, in CompCert's interpreter, and check what
#               each does; prove that from one state the copy has no
#               step and the split runs, and the same from a second
#               state of another kind; compute, for the eighteen
#               copies of zlib, what stands on each side; and check the
#               axioms
#   make clean  remove build products
#
# The split is that of ../structcopies, and the functions of zlib are
# those ../forwardjumps translates.  This builds ../structcopies first,
# and what it depends on.  Called from the top of the repository, as
# `make full` does, this is given DEPS_BUILT=1 and builds only its own
# files.
#
# overlap_clight.v is made here by clightgen, and is not kept in the
# repository.  This is exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q ../forwardjumps "" -Q ../structcopies "" -Q . ""
FILES := overlap_clight Overlap Wrap Shapes

.PHONY: all clean
all: overlap_clight.v
ifndef DEPS_BUILT
	$(MAKE) -C ../structcopies
endif
	@ccomp -interp overlap.c 2>&1 | grep -q 'ERROR: Undefined behavior' \
	  || { echo "interp: the copy was expected to be undefined"; exit 1; }
	@ccomp -interp -DSPLIT overlap.c 2>&1 \
	  | grep -q 'program terminated (exit code = 520)' \
	  || { echo "interp: the split was expected to end with 520"; exit 1; }
	@echo "interp: spikes/splitoverlap: CompCert's interpreter calls the copy undefined, and runs the split to its end"
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

overlap_clight.v: overlap.c
	clightgen -normalize overlap.c -o overlap_clight.v

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux overlap_clight.v
