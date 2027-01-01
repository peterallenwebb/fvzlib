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
#                 state, the survey of the rest of zlib with the
#                 verifier, every proof, and the check of what the claim
#                 refers to.  Run it inside the pinned switch:
#                   opam exec --switch=fvzlib -- make full
#                 It fails anywhere but the project's first target, x86-64
#                 Linux.  Elsewhere use `make full EXPLORATORY=1`.
#   make mainline everything `make full` runs but the spikes: what the
#                 record rests on.  Continuous integration runs it on
#                 every push, and `make full` once a week.  A change to
#                 a spike, or to a file a spike reads, such as one of
#                 proofs/lib, is to be given `make full` by hand.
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

.PHONY: all check clean full mainline env-check build-check differential \
        proofs \
        spikes claim mutants model-mutants campaign-record \
        campaign-inputs numbers survey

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

# Every function of the source files that have no proof, given to VST's
# start and counted for what a proof of it would meet.
# audit/survey/table.toml is the table, and this fails unless the table
# says what is found.  Needs the pinned toolchain, including VST, and
# the patched zlib tree.
survey:
	python3 -B tools/check_survey.py $(if $(JOBS),--jobs $(JOBS))

# The first line checks the script that checks the axioms: that it
# refuses a result on an axiom that is not allowed, a contract's proof on
# an axiom allowed only to results about executions, and a proof that is
# not printed.
proofs:
	python3 -B tools/check_axioms.py --self-test
	$(MAKE) -C proofs/lib
	$(MAKE) -C proofs/adler32
	$(MAKE) -C proofs/adler32_client

# Each spike once.  A spike is built after the spikes it reads, and
# spikes that do not wait for each other are built at the same time,
# SPIKE_JOBS at once.  What a spike reads is taken from its own Makefile:
# every `-Q ../NAME` there.  Rocq can load a file of another spike by no
# other way, so no spike is built before one it can read.  DEPS_BUILT=1
# tells a spike that those have been built, so it builds only its own
# files.  Called by itself, `make -C spikes/NAME`, a spike builds what it
# depends on first.  Needs `make proofs` first.
#
# SPIKES and SPIKES_KEPT together must name every directory of spikes/,
# so that none is left unchecked without it being said: the first line of
# the recipe checks that.  The order of the list is the order `make clean`
# takes.
#
# SPIKES_KEPT names the spikes that are kept in the repository and are no
# longer built by `make spikes` or `make full`.  Each was built and
# audited in every full check until the day it was put here, and can
# still be built by hand, `make -C spikes/NAME`.  No spike that is built
# may read one of them with -Q: the second line of the recipe checks
# that.  A file of one may be copied by a spike that is built, as
# spikes/initclient copies Whole.v of inflateclient, and is then checked
# where it is copied to.
#   inflateclient  kept from 2026-12-25, by the owner's decision.
#
# SPIKE_HEAVY names the spikes whose proofs hold much memory: on
# 2026-12-19 from 4.5 to 9.7 GB each, against 3.5 GB at most for the
# others.  A machine with 16 GB, which the one in continuous integration
# is, cannot hold two of them at once.  So where the machine has under
# 30 GB they are built one at a time, in the order of the list, and two
# spikes at once at most.  With 30 GB or more they are built side by
# side like the rest, three spikes at once.  tools/build_spike.py prints
# what each spike held, and fails on any machine for one that held much
# and is not named here.
SPIKES := transfer termination onescript forwardjumps structcopies \
          backwardjumps inflatestep needbits headerbits speclink \
          lengths storedcopy specstream loopinvariant storedblocks \
          specblocks badlengths pieces jumpsproven outsidecall \
          splitoverlap copiesproven writtenentries \
          initclient outsidealloc outsidebytes outsidereport \
          poolclient inputclient streamobligations twocalls shortread \
          windows wholecall dictionary callbycall tables switchended \
          tableproven tableread
SPIKES_KEPT := inflateclient
SPIKE_HEAVY := lengths storedcopy loopinvariant storedblocks badlengths \
               poolclient twocalls
SPIKE_ROOMY := $(shell awk '/^MemTotal/ { if ($$2 >= 30 * 1024 * 1024) \
  print "yes" }' /proc/meminfo 2>/dev/null)
SPIKE_JOBS ?= $(if $(SPIKE_ROOMY),3,2)
SPIKE_APART := $(if $(SPIKE_ROOMY),,$(SPIKE_HEAVY))

spike_reads = $(filter-out $(1),$(sort $(shell \
  grep -o -E -e '-Q \.\./[a-z0-9_]+' spikes/$(1)/Makefile | sed 's|.*/||')))

spikes:
	@test "$(sort $(SPIKES) $(SPIKES_KEPT))" = \
	    "$(sort $(patsubst spikes/%/Makefile,%,$(wildcard spikes/*/Makefile)))" \
	  || { echo "spikes: SPIKES and SPIKES_KEPT do not name every directory of spikes/"; \
	       exit 1; }
	@test -z "$(filter $(SPIKES),$(SPIKES_KEPT))" \
	  || { echo "spikes: a spike is named in both SPIKES and SPIKES_KEPT"; \
	       exit 1; }
	@test -z "$(filter-out $(SPIKES),$(foreach s,$(SPIKES),$(call spike_reads,$(s))))" \
	  || { echo "spikes: a spike reads a directory that SPIKES does not name"; \
	       exit 1; }
	@test -z "$(filter-out $(SPIKES),$(SPIKE_HEAVY))" \
	  || { echo "spikes: SPIKE_HEAVY names a directory that SPIKES does not"; \
	       exit 1; }
	$(MAKE) -j$(SPIKE_JOBS) --output-sync=recurse $(SPIKES:%=spike-%)

# One spike, after the spikes it reads.  The + lets the spike's own make
# take its place among the jobs.
.PHONY: $(SPIKES:%=spike-%)
$(SPIKES:%=spike-%): spike-%:
	+python3 -B tools/build_spike.py $* \
	    $(if $(filter $*,$(SPIKE_HEAVY)),--heavy)
$(foreach s,$(SPIKES),$(eval spike-$(s): $(patsubst %,spike-%,$(call spike_reads,$(s)))))

# Where memory is short, each spike of SPIKE_HEAVY waits for the one
# named before it.
one_by_one = $(if $(word 2,$(1)),$(eval spike-$(word 2,$(1)): | spike-$(firstword $(1)))$(call one_by_one,$(wordlist 2,$(words $(1)),$(1))))
$(call one_by_one,$(SPIKE_APART))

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

# Everything `full` runs but the spikes, in the same order.  The spikes
# are exploratory and nothing the record cites lives in them.  From
# 2026-12-24, by the owner's decision, they are not built on every push:
# .github/workflows/mainline.yml runs this, and full.yml runs `full` once
# a week.
mainline:
	$(MAKE) env-check
	$(MAKE) check
	$(MAKE) build-check
	$(MAKE) differential
	$(MAKE) campaign-record
	$(MAKE) campaign-inputs
	$(MAKE) numbers
	$(MAKE) survey
	$(MAKE) proofs
	$(MAKE) claim
	@echo "mainline: all checks passed$(if $(EXPLORATORY), on an exploratory target)"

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
	$(MAKE) survey
	$(MAKE) proofs
	$(MAKE) spikes
	$(MAKE) claim
	@echo "full: all checks passed$(if $(EXPLORATORY), on an exploratory target)"

clean:
	$(MAKE) -C proofs/lib clean
	$(MAKE) -C proofs/adler32 clean
	$(MAKE) -C proofs/adler32_client clean
	for d in $(SPIKES) $(SPIKES_KEPT); do $(MAKE) -C spikes/$$d clean || exit 1; done
	if [ -f $(ROCQ_MAKEFILE) ]; then $(MAKE) -f $(ROCQ_MAKEFILE) cleanall; fi
	rm -f $(ROCQ_MAKEFILE) $(ROCQ_MAKEFILE).conf
	rm -rf build
