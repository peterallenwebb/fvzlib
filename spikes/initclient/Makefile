# The client that lets zlib make its state: its contracts, the proofs of
# its functions, and the statement that it never goes wrong.  Needs the
# pinned toolchain, including VST, and the patched zlib tree: run
# `make check` at the top of the repository first.
#
#   make        translate client.c, which is inflate.c with a main after
#               it; compute that its inflate is zlib's and that the two
#               transformations give the function the contracts are
#               about; prove that the state is its fields and its gaps;
#               prove inflateStateCheck, the three reset functions and
#               inflateInit2_; prove inflate from the mode init leaves,
#               from pieces; prove inflateEnd and main; verify the whole
#               program in VST; carry that to the program as written;
#               show that the older contract of inflate is a case of
#               the one proven here;
#               say what each check cost; and check the axioms
#   make clean  remove build products
#
# The pieces of the proof of inflate are those of the spike named
# pieces, copied here with a second share, and they use that spike's
# Pieces.v.  This builds that spike first with all it depends on, and
# proofs/lib.  Called from the top of the repository, as `make full`
# does, this is given DEPS_BUILT=1 and builds only its own files.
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
         -Q ../pieces "" -Q . "" -Q $(ROOT)/proofs/lib fvzlib.proofs.lib
FILES := client_clight Whole OutsideSound InitContracts StateWhole Ptrs \
         InitResets InitMake InitClient \
         HState HCaseType HCaseTypedo HCaseStored HCaseCopy HCaseCheck \
         HCleanup HBlocksInv HBlocksPlace0 HBlocksPlace1 HBlocksPlace2 \
         HBlocksPlace3 HBlocksPlace4 HCaseHead HBlocksPlaceHead HJoin \
         ClientState EndProof MainProof WholeProg CarriedInit \
         OldContract

.PHONY: all clean
all: client_clight.v Whole.v OutsideSound.v
ifndef DEPS_BUILT
	$(MAKE) -C $(ROOT)/proofs/lib
	$(MAKE) -C ../pieces
endif
	python3 -B $(ROOT)/tools/compile_each.py --flags '$(FLAGS)' $(FILES)
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' \
	  --also $(ROOT)/audit/execution-axioms.txt .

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
