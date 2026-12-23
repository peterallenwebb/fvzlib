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
# Ten files are made here and are not kept in the repository.
# report_clight.v is made by clightgen.  OutsideSound.v is a copy of the
# file of that name in the spike named outsidecall.  ExtSpec.v,
# ExtNames.v, BytesAt.v, BytesData.v, MemBytes.v, SetGet.v, Declared.v
# and ReachSound.v are copies of the files of those names in the spike
# named outsidebytes:
# they are about any program, and here they are compiled against this
# program's copy of OutsideSound.v.  This is exploratory and not part of
# `make check`.

ROOT   := ../..
FLAGS  := -Q . "" -Q $(ROOT)/proofs/lib fvzlib.proofs.lib
COPIED := ExtSpec ExtNames BytesAt BytesData MemBytes SetGet Declared \
          ReachSound
FILES  := report_clight Contracts Assumed OutsideSound $(COPIED) \
          ArrayLoaded Carried Seen SeenCanHold

.PHONY: all clean
all: report_clight.v OutsideSound.v $(COPIED:%=%.v)
ifndef DEPS_BUILT
	$(MAKE) -C $(ROOT)/proofs/lib
endif
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' \
	  --also $(ROOT)/audit/execution-axioms.txt .

report_clight.v: report.c
	clightgen -normalize report.c -o report_clight.v

OutsideSound.v: ../outsidecall/OutsideSound.v
	cp ../outsidecall/OutsideSound.v OutsideSound.v

$(COPIED:%=%.v): %.v: ../outsidebytes/%.v
	cp $< $@

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux report_clight.v OutsideSound.v \
	  $(COPIED:%=%.v)
