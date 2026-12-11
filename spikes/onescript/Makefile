# One-script spike.  Needs the pinned toolchain, including VST, and the
# main proofs built: run `make proofs` at the top of the repository first.
#
#   make        prove each form from its script, check that the statements
#               are those proven by hand, and check the axioms
#   make clean  remove build products
#
# The files named script_*.v are not compiled by themselves.  A file
# NAME.form says what one form of a function is.  form.py puts it and the
# script together as made_NAME.v, and compiles that.  The files made_*.v
# and inflate_clight.v are made here, and are not kept in the repository.
# This is exploratory and not part of `make check`.

ROOT    := ../..
PATCHED := $(ROOT)/build/zlib-patched
include $(ROOT)/proofs/zlib.mk
FLAGS := -Q . "" -Q $(ROOT)/proofs/lib fvzlib.proofs.lib \
         -Q $(ROOT)/proofs/adler32 fvzlib.proofs.adler32 \
         -Q $(ROOT)/spec/format fvzlib.format -Q $(ROOT)/spec/api fvzlib.api
FILES := Forms CBothForm inflate_clight SyncModel SyncSpec SyncCheck
# Each form, and the script it is proven by.
FORMS := ZPlain:script_adler32_z_buffer ZTicked:script_adler32_z_buffer \
         CPlain:script_combine_internal CTicked:script_combine_internal \
         CGuarded:script_combine_internal CBoth:script_combine_internal \
         EPlain:script_combine_exported ETicked:script_combine_exported \
         SPlain:script_syncsearch STicked:script_syncsearch

.PHONY: all clean
all: inflate_clight.v
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	for p in $(FORMS); do \
	  python3 form.py $${p%%:*} $${p##*:}.v $(FLAGS) || exit 1; done
	rocq compile $(FLAGS) Same.v
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

inflate_clight.v: $(PATCHED)/inflate.c
	clightgen -normalize -I $(PATCHED) $(ZLIB_DEFINES) $(PATCHED)/inflate.c \
	  -o inflate_clight.v

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux made_*.v inflate_clight.v
