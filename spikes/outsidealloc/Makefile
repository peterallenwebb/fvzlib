# A program that gets memory from a function outside it, carried to a
# statement about executions; and a model of the two memory functions
# that meets the contracts drafted for them.  Needs the pinned toolchain,
# including VST.
#
#   make        translate alloc.c; prove its main against the contracts
#               drafted for zcalloc, zcfree and memset; verify the whole
#               program against a specification made from them; carry
#               that to executions under the hypothesis that the outside
#               functions meet their contracts; prove that a model of
#               zcalloc and zcfree does meet them; and check the axioms
#   make clean  remove build products
#
# This builds ../../proofs/lib first.  Called from the top of the
# repository, as `make full` does, it is given DEPS_BUILT=1 and builds
# only its own files.
#
# alloc_clight.v is made here by clightgen, and is not kept in the
# repository.  The theorem about outside functions was a copy here of a
# file of the spike named outsidecall until 2026-12-24.  It is now
# proofs/lib/OutsideSound.v.  This is exploratory and not part of
# `make check`.

ROOT  := ../..
FLAGS := -Q . "" -Q $(ROOT)/proofs/lib fvzlib.proofs.lib
FILES := alloc_clight Contracts Assumed Carried Rebuilt Ghost \
         Split Model

.PHONY: all clean
all: alloc_clight.v
ifndef DEPS_BUILT
	$(MAKE) -C $(ROOT)/proofs/lib
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' \
	  --also $(ROOT)/audit/execution-axioms.txt .

alloc_clight.v: alloc.c
	clightgen -normalize alloc.c -o alloc_clight.v

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux alloc_clight.v
