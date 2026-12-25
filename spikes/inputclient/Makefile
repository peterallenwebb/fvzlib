# A client of adler32.c that takes its input from outside the program, a
# byte a call, and a statement, in CompCert's words, that every
# behaviour of it is a run that returns.  Needs the pinned toolchain,
# including VST.
#
#   make        translate input.c; prove take and main, with ticks,
#               against the contract of the outside function next;
#               verify the whole program with ticks; carry that to
#               executions under a hypothesis about what next does with
#               the bytes of memory; carry it to the program as written
#               by the theorems of proofs/lib about ticks; prove that
#               the hypothesis about next can hold; check that three
#               wrong versions fail; and check the axioms
#   make wrong  the three wrong versions alone
#   make clean  remove build products
#
# This reads the built files of proofs/lib and proofs/adler32, and of
# the spikes named outsidebytes and poolclient.  Called from the top of
# the repository, as `make full` does, it is given DEPS_BUILT=1 and
# builds only its own files.
#
# input_clight.v is made by clightgen and is not kept in the
# repository.  WrongBudget.v and WrongTake.v are made here from
# InputTicked.v, each by one change, and are not kept either.  This is
# exploratory and not part of `make check`.

ROOT    := ../..
PATCHED := $(ROOT)/build/zlib-patched
include $(ROOT)/proofs/zlib.mk
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q ../inflatestep "" -Q ../needbits "" -Q ../headerbits "" \
         -Q ../lengths "" -Q ../storedcopy "" -Q ../storedblocks "" \
         -Q ../pieces "" -Q ../initclient "" -Q ../outsidebytes "" \
         -Q ../poolclient "" -Q . "" \
         -Q $(ROOT)/proofs/adler32 fvzlib.proofs.adler32 \
         -Q $(ROOT)/proofs/lib fvzlib.proofs.lib \
         -Q $(ROOT)/spec/format fvzlib.format -Q $(ROOT)/spec/api fvzlib.api
FILES := input_clight OneValue NextModel InputTicked InputProg InputSafe \
         InputBytes InputEnds NextCanHold

.PHONY: all wrong clean
all: input_clight.v
ifndef DEPS_BUILT
	$(MAKE) -C $(ROOT)/proofs/lib
	$(MAKE) -C $(ROOT)/proofs/adler32
	$(MAKE) -C ../poolclient
endif
	python3 -B $(ROOT)/tools/compile_each.py --flags '$(FLAGS)' $(FILES)
	$(MAKE) wrong
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' \
	  --also $(ROOT)/audit/execution-axioms.txt .

input_clight.v: input.c $(PATCHED)/adler32.c
	clightgen -normalize -I $(PATCHED) $(ZLIB_DEFINES) input.c \
	  -o input_clight.v

# A wrong version has to fail, and where it is expected to: $(1) is the
# file, $(2) a part of the error it must give.
define must_fail
	@out=$$(rocq compile $(FLAGS) $(1).v 2>&1); \
	if [ $$? -eq 0 ]; then \
	  echo "wrong: ERROR $(1).v compiled"; exit 1; fi; \
	if ! printf '%s' "$$out" | grep -q -F $(2); then \
	  echo "wrong: ERROR $(1).v failed otherwise than expected"; \
	  printf '%s\n' "$$out" | tail -n 5; exit 1; fi; \
	echo "wrong: $(1).v fails, as it should"
endef

# WrongBudget.v: the counter starts one lower.  WrongTake.v: take's
# contract asks one tick fewer.  WrongModel.v, which is kept, is a
# model of next that may change memory.
wrong:
	sed -e 's/4373/4372/g' -e 's/4374/4373/g' InputTicked.v > WrongBudget.v
	sed -e 's/cap + 2 <= t <=/cap + 1 <= t <=/' InputTicked.v > WrongTake.v
	@! cmp -s InputTicked.v WrongBudget.v && ! cmp -s InputTicked.v WrongTake.v \
	  || { echo "wrong: ERROR a wrong version is the same as the right one"; exit 1; }
	$(call must_fail,WrongBudget,'Cannot find witness')
	$(call must_fail,WrongTake,'No matching clauses for match')
	$(call must_fail,WrongModel,'mem_evolve')

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux input_clight.v WrongBudget.v \
	  WrongTake.v
