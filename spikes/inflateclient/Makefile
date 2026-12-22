# A client of inflate, carried to a statement about executions.  Needs
# the pinned toolchain, including VST, and the patched zlib tree: run
# `make check` at the top of the repository first.
#
#   make        translate client.c, which is inflate.c with a main after
#               it; compute that its inflate is zlib's and that the two
#               transformations give the function the contracts are
#               about; prove main; verify the whole program in VST;
#               carry that to the program as written; and check the
#               axioms
#   make clean  remove build products
#
# The proof of inflate is that of the spike named pieces, which this
# builds first with all it depends on, and proofs/lib.  Called from the
# top of the repository, as `make full` does, this is given DEPS_BUILT=1
# and builds only its own files.
#
# Two files are made here and are not kept in the repository.
# client_clight.v is made by clightgen.  OutsideSound.v is a copy of the
# file of that name in the spike named outsidecall: the theorem there is
# about any program, and that spike's directory cannot be put on the
# load path beside the others, since two of them have a file of one
# name.
#
# This is exploratory and not part of `make check`.

ROOT    := ../..
PATCHED := $(ROOT)/build/zlib-patched
include $(ROOT)/proofs/zlib.mk
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q ../inflatestep "" -Q ../needbits "" -Q ../headerbits "" \
         -Q ../lengths "" -Q ../storedcopy "" -Q ../storedblocks "" \
         -Q ../badlengths "" -Q ../pieces "" -Q . "" \
         -Q $(ROOT)/proofs/lib fvzlib.proofs.lib
FILES := client_clight Whole Client StateMem ClientMain ClientWhole \
         OutsideSound Carried

.PHONY: all clean
all: client_clight.v OutsideSound.v
ifndef DEPS_BUILT
	$(MAKE) -C $(ROOT)/proofs/lib
	$(MAKE) -C ../pieces
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' \
	  --also $(ROOT)/audit/execution-axioms.txt .

client_clight.v: client.c $(PATCHED)/inflate.c
	clightgen -normalize -I $(PATCHED) $(ZLIB_DEFINES) client.c \
	  -o client_clight.v

OutsideSound.v: ../outsidecall/OutsideSound.v
	cp ../outsidecall/OutsideSound.v OutsideSound.v

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux client_clight.v OutsideSound.v
