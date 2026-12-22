# The removal of forward jumps, proven: a small program taken through
# the theorem, and the real functions held to it.  Needs the pinned
# toolchain, including VST, and the patched zlib tree: run `make check`
# at the top of the repository first.
#
#   make        translate jump.c; verify the program without its jumps in
#               VST and carry that to the program as written; check that
#               inflate and inflateBack pass the checks of the removal
#               that is proven, and that it gives the functions the
#               spikes use; check four functions it must refuse; and
#               check the axioms
#   make clean  remove build products
#
# The theorem is in ../../proofs/lib: Jumps.v, JumpsSound.v and
# ClightDeterminate.v.  The real functions are those ../forwardjumps
# translates and makes.  This builds ../../proofs/lib and ../forwardjumps
# first, and what that depends on.  Called from the top of the
# repository, as `make full` does, this is given DEPS_BUILT=1 and builds
# only its own files.
#
# jump_clight.v is made here by clightgen, and is not kept in the
# repository.  This is exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q . "" \
         -Q $(ROOT)/proofs/lib fvzlib.proofs.lib
FILES := jump_clight Join Real Wrong

.PHONY: all clean
all: jump_clight.v
ifndef DEPS_BUILT
	$(MAKE) -C $(ROOT)/proofs/lib
	$(MAKE) -C ../forwardjumps
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' \
	  --also $(ROOT)/audit/execution-axioms.txt .

jump_clight.v: jump.c
	clightgen -normalize jump.c -o jump_clight.v

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux jump_clight.v
