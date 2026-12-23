# The contracts for a client that lets zlib make its state, and the
# proofs of those that are proven so far.  Needs the pinned toolchain,
# including VST, and the patched zlib tree: run `make check` at the top
# of the repository first.
#
#   make        translate client.c, which is inflate.c with a main after
#               it; compute that its inflate is zlib's and that the two
#               transformations give the function the contracts are
#               about; check that every contract and the statement are
#               well formed; prove that the state is its fields and its
#               gaps; prove inflateStateCheck, the three reset functions
#               and inflateInit2_ against their contracts; and check the
#               axioms
#   make clean  remove build products
#
# The contracts are written over those of the spike named storedblocks,
# which this builds first with all it depends on, and proofs/lib.
# Called from the top of the repository, as `make full` does, this is
# given DEPS_BUILT=1 and builds only its own files.
#
# Three files are made here and are not kept in the repository.
# client_clight.v is made by clightgen.  Whole.v is a copy of the file
# of that name in the spike named inflateclient: what it computes there
# for the first client it computes here for this one.  OutsideSound.v is
# a copy of the file of that name in the spike named outsidecall, as in
# inflateclient.
#
# This is exploratory and not part of `make check`.

ROOT    := ../..
PATCHED := $(ROOT)/build/zlib-patched
include $(ROOT)/proofs/zlib.mk
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q ../inflatestep "" -Q ../needbits "" -Q ../headerbits "" \
         -Q ../lengths "" -Q ../storedcopy "" -Q ../storedblocks "" \
         -Q . "" -Q $(ROOT)/proofs/lib fvzlib.proofs.lib
FILES := client_clight Whole OutsideSound InitContracts StateWhole Ptrs \
         InitResets InitMake InitClient

.PHONY: all clean
all: client_clight.v Whole.v OutsideSound.v
ifndef DEPS_BUILT
	$(MAKE) -C $(ROOT)/proofs/lib
	$(MAKE) -C ../storedblocks
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

client_clight.v: client.c $(PATCHED)/inflate.c
	clightgen -normalize -I $(PATCHED) $(ZLIB_DEFINES) client.c \
	  -o client_clight.v

Whole.v: ../inflateclient/Whole.v
	cp ../inflateclient/Whole.v Whole.v

OutsideSound.v: ../outsidecall/OutsideSound.v
	cp ../outsidecall/OutsideSound.v OutsideSound.v

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux client_clight.v Whole.v \
	  OutsideSound.v
