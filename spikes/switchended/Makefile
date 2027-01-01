# A `break` at the end of a `switch`, proven to keep a program's
# behaviour.  Needs the pinned toolchain: run `make check` at the top of
# the repository first.
#
#   make        compile the transformation and the proof that the
#               program so changed behaves as the program written;
#               count the switches of zlib that it changes, and check
#               that the count names every file of zlib translated;
#               translate last.c, verify it in VST with its switch
#               ended, and carry that to the program as written; check
#               that the wrong versions fail; and check the axioms
#   make wrong  the wrong versions alone
#   make clean  remove build products
#
# The proof stands on ../../proofs/lib: Executions.v, ClightDeterminate.v
# and GuardSound.v, and the small program on Soundness.v there, which
# needs VST.  The count is over zlib as ../forwardjumps translates it.
# This builds ../../proofs/lib and ../forwardjumps first.  Called from
# the top of the repository, as `make full` does, this is given
# DEPS_BUILT=1 and builds only its own files.
#
# last_clight.v is made here by clightgen, and is not kept in the
# repository.
#
# The wrong versions are made by wrong.py under wrong/, each by one
# change to a file that is kept, and are not kept.  This is exploratory
# and not part of `make check`.
#
# The axioms are checked twice.  AxiomAudit.v prints every result that is
# not about how a program runs, the proofs in VST among them, and is
# checked against the six allowed axioms alone.  ExecutionAudit.v prints
# the results about executions, which may also rest on the five of
# audit/execution-axioms.txt.  --complete requires that every lemma,
# theorem and example of the spike is printed in one of the two.

ROOT  := ../..
FLAGS := -Q . "" -Q ../forwardjumps "" \
         -Q $(ROOT)/proofs/lib fvzlib.proofs.lib
FILES := EndSwitch EndSwitchSound SwitchCount InZlib last_clight Join

.PHONY: all wrong clean
all: last_clight.v
ifndef DEPS_BUILT
	$(MAKE) -C $(ROOT)/proofs/lib
	$(MAKE) -C ../forwardjumps
endif
	python3 -B units.py ../forwardjumps InZlib.v
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	$(MAKE) wrong
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' --complete .
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' \
	  --audit ExecutionAudit.v \
	  --also $(ROOT)/audit/execution-axioms.txt .

# Each wrong version is a change to one of the files, which has to stop
# a named proof.
wrong:
	python3 -B wrong.py --flags '$(FLAGS)'

last_clight.v: last.c
	clightgen -normalize last.c -o last_clight.v

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux last_clight.v
	rm -rf wrong
