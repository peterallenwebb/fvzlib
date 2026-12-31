# inflate_table, proven of zlib's C.  The third part of question 4 of
# Milestone 3.  Needs the pinned toolchain, including VST, and the
# patched zlib tree: run `make check` at the top of the repository
# first.
#
#   make        prove, in VST, that zlib's inflate_table with its
#               structure copies split returns and writes what the
#               model of ../tables answers, for the code of the code
#               lengths and for literal and length codes; prove the
#               same for every kind of code of the function with a
#               `break` added at the end of its `switch`; check that
#               the two proofs are one text; check that the function
#               with the `break` is what the transformation of
#               ../switchended makes; check that the wrong versions
#               fail; and check the axioms
#   make wrong  the wrong versions alone
#   make clean  remove build products
#
# This builds ../structcopies first, which builds ../forwardjumps and
# ../transfer, then ../tables and ../switchended.  The translated zlib
# and the split function are taken from the first, the model and what
# is proven of it from the second, and the transformation that adds
# the `break` from the last.  ../tables tests its model against pristine zlib,
# so called by itself this needs `make differential` at the top first.
# Called from the top of the repository, as `make full` does, this is
# given DEPS_BUILT=1 and builds only its own files.
#
# The wrong versions are made by wrong.py under wrong/, each by one
# change to a file that is kept, and are not kept.  This is exploratory
# and not part of `make check`.

ROOT  := ../..
FLAGS := -Q ../tables "" -Q ../transfer "" -Q ../forwardjumps "" \
         -Q ../structcopies "" -Q ../switchended "" -Q . "" \
         -Q $(ROOT)/spec/format fvzlib.format
FILES := Loop Parts Bridge Frame PartA PartB PartC PartD Body Tail SetUp \
         CountsZ Pre SortV RoomFor WholeDefs Ended Applied Constants Whole \
         WholeEnded
WRONG_JOBS ?= 4

.PHONY: all wrong clean
all:
ifndef DEPS_BUILT
	$(MAKE) -C ../structcopies
	$(MAKE) -C ../tables
	$(MAKE) -C ../switchended
endif
	python3 -B ended.py --check
	python3 -B $(ROOT)/tools/compile_each.py --flags '$(FLAGS)' $(FILES)
	$(MAKE) wrong
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

# Each wrong version is a change to one of the files, which has to stop
# a named proof.
wrong:
	python3 -B wrong.py --flags '$(FLAGS)' --jobs $(WRONG_JOBS)

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
	rm -rf wrong
