# A client of zlib over an allocator that is part of the program: zlib's
# inflate.c and zutil.c as zlib ships them, a pool of ours beneath
# malloc and free, and a main that hands its result to an outside
# function.  Nothing is assumed of an allocator.  Needs the pinned
# toolchain, including VST, and the patched zlib tree: run `make check`
# at the top of the repository first.
#
#   make          translate client.c; state an interface for allocators
#                 and prove that the pool meets it; compute that the
#                 client's inflate is zlib's and that the two
#                 transformations give the function the contracts are
#                 about; prove inflateInit2_, inflateEnd, zcalloc and
#                 zcfree for any allocator of the interface; prove the
#                 pool's functions, the program's malloc and free, and
#                 main; verify the whole program in VST; carry that to
#                 the program as written; prove what holds at every
#                 call of report; say what each check cost; and check
#                 the axioms
#   make refused  the same for a pool whose cell is smaller than zlib's
#                 state, in refused/: the client then reports -4
#   make large    the same for a pool of 8 cells of 262144 bytes, in
#                 large/
#   make leak     a wrong client that does not call inflateEnd, in
#                 leak/: the proof of its main fails
#   make clean    remove build products
#
# CELLW is the number of 8-byte words in a cell of the pool and NCELLS
# the number of cells.  `make` builds 2 cells of 32768 bytes.  The other
# three targets are not part of `make`, and so not of `make full`: each
# builds nearly all of this again for another program.
#
# The contracts of zlib's other functions and the proof of inflate are
# those of the spike named initclient.  The models of memcpy and memset
# in bytes are those of the spike named outsidebytes.  This builds that
# spike first with all it depends on, and proofs/lib.  Called from the
# top of the repository, as `make full` does, this is given DEPS_BUILT=1
# and builds only its own files.
#
# Three files are made here and are not kept in the repository.
# prog_clight.v is made by clightgen.  PoolSize.v holds the two sizes.
# ArrayLoaded.v is a copy of the file of that name in the spike named
# outsidereport.
#
# This is exploratory and not part of `make check`.

ROOT    := ../..
PATCHED := $(ROOT)/build/zlib-patched
include $(ROOT)/proofs/zlib.mk
CELLW   := 4096
NCELLS  := 2
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q ../inflatestep "" -Q ../needbits "" -Q ../headerbits "" \
         -Q ../lengths "" -Q ../storedcopy "" -Q ../storedblocks "" \
         -Q ../pieces "" -Q ../initclient "" -Q ../outsidebytes "" \
         -Q . "" -Q $(ROOT)/proofs/lib fvzlib.proofs.lib
MADE  := prog_clight PoolSize ArrayLoaded
POOL  := AllocAPI Base PoolContracts PoolFacts PoolCount PoolExtent \
         MallocStd StartAddr PoolStart
ZLIB  := ZWhole ZClient ZBoth ZBothKeep ZResets ZInitAny ZEndAny ZutilAny
PROG  := RStatement RMain RAssemble
RUNS  := IntLoaded GhostNext SplitNext AfterNext RCarried RCanHold RBytes \
         RWitness RDeclared
FILES := prog_clight PoolSize $(POOL) $(ZLIB) $(PROG) ArrayLoaded $(RUNS) \
         RFits

# One directory up, for the three targets that build in a directory of
# their own.
UP_FLAGS := $(subst -Q ../,-Q ../../,$(FLAGS))
KEPT     := $(POOL) $(ZLIB) $(PROG) $(RUNS) RFits RRefused WrongLeak

.PHONY: all refused large leak clean
all: prog_clight.v PoolSize.v ArrayLoaded.v
ifndef DEPS_BUILT
	$(MAKE) -C $(ROOT)/proofs/lib
	$(MAKE) -C ../outsidebytes
endif
	python3 -B $(ROOT)/tools/compile_each.py --flags '$(FLAGS)' $(FILES)
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' \
	  --also $(ROOT)/audit/execution-axioms.txt .

prog_clight.v: client.c pool.h poolstd.h $(PATCHED)/inflate.c \
               $(PATCHED)/zutil.c Makefile
	clightgen -normalize -I $(PATCHED) $(ZLIB_DEFINES) -DCELLW=$(CELLW) \
	  -DNCELLS=$(NCELLS) client.c -o prog_clight.v

PoolSize.v: Makefile
	printf 'Require Import ZArith.\nDefinition cellw : Z := %s.\nDefinition ncells : Z := %s.\n' \
	  $(CELLW) $(NCELLS) > PoolSize.v

ArrayLoaded.v: ../outsidereport/ArrayLoaded.v
	cp ../outsidereport/ArrayLoaded.v ArrayLoaded.v

# $(call other,DIRECTORY,CELLW,NCELLS,C FILE,FILES)
define other
	rm -rf $(1) && mkdir $(1)
	cp $(KEPT:%=%.v) ../outsidereport/ArrayLoaded.v $(1)/
	clightgen -normalize -I $(PATCHED) $(ZLIB_DEFINES) -DCELLW=$(2) \
	  -DNCELLS=$(3) $(4) -o $(1)/prog_clight.v
	printf 'Require Import ZArith.\nDefinition cellw : Z := %s.\nDefinition ncells : Z := %s.\n' \
	  $(2) $(3) > $(1)/PoolSize.v
	cd $(1) && python3 -B ../$(ROOT)/tools/compile_each.py \
	  --flags '$(UP_FLAGS)' $(5)
endef

refused:
	$(call other,refused,512,2,client.c,$(filter-out RFits,$(FILES)) RRefused)

large:
	$(call other,large,32768,8,client.c,$(FILES))

leak:
	$(call other,leak,$(CELLW),$(NCELLS),leak.c,prog_clight PoolSize \
	  AllocAPI Base PoolContracts PoolFacts PoolCount MallocStd PoolStart \
	  ZWhole ZClient ZBoth ZBothKeep ZResets ZInitAny RStatement WrongLeak)

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux prog_clight.v PoolSize.v \
	  ArrayLoaded.v
	rm -rf refused large leak
