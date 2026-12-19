# Build and check the fvzlib specifications.
#
#   make          compile the Rocq sources, which also runs the test vectors
#   make check    compile, then run the layer, assumption, trace, patch,
#                 and precondition review checks
#   make full     everything: the toolchain and target check, `make check`,
#                 the check that the verified source is the built source,
#                 the differential test of the reference model against
#                 zlib, the check of the kept record of the campaigns,
#                 the inputs kept from them given to zlib and the decoders
#                 again, the check of the numbers that the documents
#                 state, every proof, and the check of what the claim
#                 refers to.  Run it inside the pinned switch:
#                   opam exec --switch=fvzlib -- make full
#                 It fails anywhere but the project's first target, x86-64
#                 Linux.  Elsewhere use `make full EXPLORATORY=1`.
#   make mutants  mutation testing: change adler32.c in several hundred
#                 small ways and check that a proof fails for each.  Needs
#                 `make check` and `make proofs` first.  Took 24, 50, and
#                 46 minutes in three runs with JOBS=14 on sixteen
#                 processors, so `make full` does not run it.
#                 JOBS sets how many mutants are checked at once.
#                 PART=K/N checks part K of N of them.
#   make model-mutants
#                 mutation testing of the reference decoders: change the
#                 Rocq definitions they are made of in about a thousand
#                 small ways and check that the differential test fails
#                 for each, or that the mutant is listed in
#                 audit/mutants-model.toml.  Needs `make` and `make
#                 differential` first.  Takes about 45 minutes, and took
#                 up to 80, eight at a time on sixteen processors, so
#                 `make full` does not run it.  JOBS sets how many at a
#                 time.  PART=K/N tries part K of N of them.
#                 .github/workflows/mutants.yml runs both mutant checks
#                 once a week, each in four parts.
#   make clean    remove build products
#
# tools/bootstrap.sh installs the pinned toolchain.
#
# UPSTREAM is the pinned upstream zlib tree.  It is a git submodule, so run
# `git submodule update --init` once after cloning.

ROCQ_MAKEFILE := Makefile.rocq
UPSTREAM ?= upstream/zlib

.PHONY: all check clean full env-check build-check differential proofs \
        spikes claim mutants model-mutants campaign-record \
        campaign-inputs numbers

all: $(ROCQ_MAKEFILE)
	$(MAKE) -f $(ROCQ_MAKEFILE)

$(ROCQ_MAKEFILE): _CoqProject
	rocq makefile -f _CoqProject -o $(ROCQ_MAKEFILE)

check: all
	python3 tools/check_layers.py
	python3 tools/check_assumptions.py
	python3 tools/check_trace.py --upstream $(UPSTREAM) --strict
	python3 tools/check_patches.py --upstream $(UPSTREAM)
	python3 tools/check_preconditions.py

env-check:
	python3 tools/check_env.py $(if $(EXPLORATORY),--exploratory)

build-check:
	python3 tools/check_build.py

differential:
	python3 -B tools/check_differential.py

# A campaign is run by hand: tools/campaign.py.  This checks what is kept
# of the runs, in tests/campaign.  It runs after the differential test, to
# say whether a kept report is of the program that test extracted.
campaign-record:
	python3 -B tools/check_campaign.py

# The inputs kept in tests/campaign, given again to zlib and to the
# decoders that the differential test built.  Needs `make differential`
# first.
campaign-inputs:
	python3 -B tools/check_campaign_inputs.py $(if $(JOBS),--jobs $(JOBS))

# The numbers that the README and the reviewers' guides state, each
# counted afresh.  audit/numbers.toml lists them.  It reads the report
# that `differential` has just written.
numbers:
	python3 -B tools/check_numbers.py

proofs:
	$(MAKE) -C proofs/lib
	$(MAKE) -C proofs/adler32
	$(MAKE) -C proofs/adler32_client

# Each spike once, in order of dependence: a spike comes after the ones it
# reads.  DEPS_BUILT=1 tells a spike that those have just been built, so
# it builds only its own files.  Called by itself, `make -C spikes/NAME`,
# a spike builds what it depends on first.  Needs `make proofs` first.
# SPIKES must name every directory of spikes/, so that none is left
# unchecked: the first line of the recipe checks that.
SPIKES := transfer termination onescript forwardjumps structcopies \
          backwardjumps inflatestep needbits headerbits speclink \
          lengths storedcopy specstream loopinvariant storedblocks

spikes:
	@test "$(sort $(SPIKES))" = \
	    "$(sort $(patsubst spikes/%/Makefile,%,$(wildcard spikes/*/Makefile)))" \
	  || { echo "spikes: SPIKES does not name every directory of spikes/"; \
	       exit 1; }
	for d in $(SPIKES); do \
	  $(MAKE) -C spikes/$$d DEPS_BUILT=1 || exit 1; done

# The claim names things the proofs define, so this runs after them.
claim:
	python3 -B tools/check_claim.py --upstream $(UPSTREAM)

# PART=K/N checks part K of N of the mutants, for a machine with few
# processors: every Nth of the whole list, starting at the Kth.
# .github/workflows/mutants.yml runs the parts.
mutants:
	python3 -B tools/check_mutants.py $(if $(JOBS),--jobs $(JOBS)) \
	    $(if $(PART),--part $(PART))

model-mutants:
	python3 -B tools/check_model_mutants.py $(if $(JOBS),--jobs $(JOBS)) \
	    $(if $(PART),--part $(PART))

# In this order: a wrong toolchain stops the run at once, and `check` makes
# the patched tree that the later steps read.
full:
	$(MAKE) env-check
	$(MAKE) check
	$(MAKE) build-check
	$(MAKE) differential
	$(MAKE) campaign-record
	$(MAKE) campaign-inputs
	$(MAKE) numbers
	$(MAKE) proofs
	$(MAKE) spikes
	$(MAKE) claim
	@echo "full: all checks passed$(if $(EXPLORATORY), on an exploratory target)"

clean:
	$(MAKE) -C proofs/lib clean
	$(MAKE) -C proofs/adler32 clean
	$(MAKE) -C proofs/adler32_client clean
	for d in $(SPIKES); do $(MAKE) -C spikes/$$d clean || exit 1; done
	if [ -f $(ROCQ_MAKEFILE) ]; then $(MAKE) -f $(ROCQ_MAKEFILE) cleanall; fi
	rm -f $(ROCQ_MAKEFILE) $(ROCQ_MAKEFILE).conf
	rm -rf build
