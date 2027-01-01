# A caller reads back what inflate_table wrote.  Milestone 4, after the
# review of 2027-01-01 of spikes/tableproven.  Needs the pinned
# toolchain, including VST, and the patched zlib tree: run `make check`
# at the top of the repository first.
#
#   make        compile the two clients against zlib with a C compiler
#               and run them, and each with a check made wrong;
#               translate the two clients; verify each whole program in
#               VST with its copies split and its `switch` ended, its
#               main proven to return 0, and carry that to the program
#               as written; check that the wrong versions fail; and
#               check the axioms
#   make run    the clients compiled and run, alone
#   make wrong  the wrong versions alone
#   make clean  remove build products
#
# This builds ../tableproven first, which builds what it stands on.
# The contract of inflate_table, its proof and the model are taken from
# there.  Called from the top of the repository, as `make full` does,
# this is given DEPS_BUILT=1 and builds only its own files.
#
# readone_clight.v and readtwo_clight.v are made here by clightgen and
# are not kept in the repository.
#
# The wrong versions are made by wrong.py under wrong/, each by one
# change to a file that is kept, and are not kept.  This is exploratory
# and not part of `make check`.
#
# The axioms are checked twice.  AxiomAudit.v prints every result that is
# not about how a program runs, the proofs in VST among them, and is
# checked against the six allowed axioms alone.  ExecutionAudit.v prints
# the eight statements about how the two clients run, which may also
# rest on the five of audit/execution-axioms.txt.  --complete requires
# that every lemma, theorem and example of the spike is printed in one
# of the two.

ROOT    := ../..
PATCHED := $(ROOT)/build/zlib-patched
BUILD   := $(ROOT)/build/tableread
include $(ROOT)/proofs/zlib.mk
FLAGS := -Q ../tables "" -Q ../transfer "" -Q ../forwardjumps "" \
         -Q ../structcopies "" -Q ../switchended "" -Q ../tableproven "" \
         -Q . "" \
         -Q $(ROOT)/spec/format fvzlib.format \
         -Q $(ROOT)/proofs/lib fvzlib.proofs.lib
FILES := ClientStart readone_clight OneProgram OneMain OneWhole \
         readtwo_clight TwoProgram TwoMain TwoWhole
WRONG_JOBS ?= 4

.PHONY: all run wrong clean
all: readone_clight.v readtwo_clight.v
ifndef DEPS_BUILT
	$(MAKE) -C ../tableproven
endif
	$(MAKE) run
	python3 -B $(ROOT)/tools/compile_each.py --flags '$(FLAGS)' $(FILES)
	$(MAKE) wrong
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' --complete .
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' \
	  --audit ExecutionAudit.v \
	  --also $(ROOT)/audit/execution-axioms.txt .

%_clight.v: %.c $(PATCHED)/inftrees.c
	clightgen -normalize -I $(PATCHED) $(ZLIB_DEFINES) $< -o $@

# The clients as a C compiler makes them, run against zlib's own
# inflate_table.
run:
	python3 -B run.py --include $(PATCHED) --defines '$(ZLIB_DEFINES)' \
	  --out $(BUILD)

# Each wrong version is a change to one of the files, which has to stop
# a named proof.
wrong:
	python3 -B wrong.py --flags '$(FLAGS)' --jobs $(WRONG_JOBS) \
	  --clightgen 'clightgen -normalize -I ../../$(PATCHED) $(ZLIB_DEFINES)'

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux readone_clight.v readtwo_clight.v
	rm -rf wrong $(BUILD)
