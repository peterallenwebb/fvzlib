# A call of a function from outside the program, and what an assumed
# contract for it comes to in a statement about executions.  Needs the
# pinned toolchain, including VST.
#
#   make        translate outside.c; prove its functions against
#               contracts, one of them the assumed contract for memcpy;
#               show that the way the project has taken a verified
#               program to executions cannot pass an outside call; verify
#               the whole program against a specification made from the
#               contracts; carry that to executions under a hypothesis
#               that the outside functions meet their contracts; and
#               check the axioms
#   make clean  remove build products
#
# This builds ../../proofs/lib first.  Called from the top of the
# repository, as `make full` does, it is given DEPS_BUILT=1 and builds
# only its own files.
#
# outside_clight.v is made here by clightgen, and is not kept in the
# repository.  This is exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q . "" -Q $(ROOT)/proofs/lib fvzlib.proofs.lib
FILES := outside_clight Contracts NoOutside Null Assumed OutsideSound Carried

.PHONY: all clean
all: outside_clight.v
ifndef DEPS_BUILT
	$(MAKE) -C $(ROOT)/proofs/lib
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' \
	  --also $(ROOT)/audit/execution-axioms.txt .

outside_clight.v: outside.c
	clightgen -normalize outside.c -o outside_clight.v

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux outside_clight.v
