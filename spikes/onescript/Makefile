# One-script spike.  Needs the pinned toolchain, including VST, and the
# main proofs built: run `make proofs` at the top of the repository first.
#
#   make        prove each form from its script, check that the statements
#               are those proven by hand, and check the axioms
#   make clean  remove build products
#
# The three files named script_*.v are not compiled by themselves.  Each
# is loaded by the files that prove one form of a function.  This is
# exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q . "" -Q $(ROOT)/proofs/lib fvzlib.proofs.lib \
         -Q $(ROOT)/proofs/adler32 fvzlib.proofs.adler32 \
         -Q $(ROOT)/spec/format fvzlib.format -Q $(ROOT)/spec/api fvzlib.api
FILES := Forms CBothForm ZPlain ZTicked CPlain CTicked CGuarded CBoth \
         EPlain ETicked Same

.PHONY: all clean
all:
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
