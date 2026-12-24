# A program that hands bytes to a function outside it, and a statement,
# in CompCert's words, of what the bytes are at every such call.  Needs
# the pinned toolchain, including VST.
#
#   make        translate report.c; prove its main against the contracts
#               of its four outside functions; verify the whole program
#               against a specification made from them; carry that to
#               executions under the hypothesis that the outside
#               functions meet their contracts; prove that at every call
#               of report the memory holds the bytes the contract says;
#               prove, under hypotheses about events, that every
#               event that names report carries those bytes, in every
#               behaviour of the program; prove that the hypothesis
#               about report's events can hold; and check the axioms
#   make clean  remove build products
#
# This builds ../../proofs/lib first.  Called from the top of the
# repository, as `make full` does, it is given DEPS_BUILT=1 and builds
# only its own files.
#
# Seven files are made here and are not kept in the repository.
# report_clight.v is made by clightgen.  ExtSpec.v, ExtNames.v,
# BytesAt.v, BytesData.v, MemBytes.v and SetGet.v are copies of the
# files of those names in the spike named outsidebytes: they are about
# any program.  OutsideSound.v, Declared.v and ReachSound.v were copies
# here too until 2026-12-24.  They are now in proofs/lib.  This is
# exploratory and not part of `make check`.

ROOT   := ../..
FLAGS  := -Q . "" -Q $(ROOT)/proofs/lib fvzlib.proofs.lib
COPIED := ExtSpec ExtNames BytesAt BytesData MemBytes SetGet
FILES  := report_clight Contracts Assumed $(COPIED) \
          ArrayLoaded Carried Seen SeenCanHold

.PHONY: all clean
all: report_clight.v $(COPIED:%=%.v)
ifndef DEPS_BUILT
	$(MAKE) -C $(ROOT)/proofs/lib
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' \
	  --also $(ROOT)/audit/execution-axioms.txt .

report_clight.v: report.c
	clightgen -normalize report.c -o report_clight.v

$(COPIED:%=%.v): %.v: ../outsidebytes/%.v
	cp $< $@

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux report_clight.v \
	  $(COPIED:%=%.v)
