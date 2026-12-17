# Forward jumps spike.  Needs the pinned toolchain, including VST, and the
# patched zlib tree: run `make check` at the top of the repository first.
#
#   make        translate the library's fifteen source files, run the
#               removal of forward jumps on the real functions, count,
#               try VST's start on inflate, and check the axioms
#   make clean  remove build products
#
# GotoElim.v is the one in ../transfer, and is compiled there.  The files
# named *_clight.v are made here by clightgen, and are not kept in the
# repository.  Called from the top of the repository, as `make full`
# does, this is given DEPS_BUILT=1 and does not compile GotoElim.v:
# ../transfer was built just before.  This is exploratory and not part
# of `make check`.

ROOT    := ../..
PATCHED := $(ROOT)/build/zlib-patched
include $(ROOT)/proofs/zlib.mk
FLAGS   := -Q ../transfer "" -Q . ""
SOURCES := adler32 compress crc32 deflate gzclose gzlib gzread gzwrite \
           infback inffast inflate inftrees trees uncompr zutil
CLIGHT  := $(SOURCES:%=%_clight.v)
FILES   := Leave Made Census Start

.PHONY: all clean
all: $(CLIGHT)
ifndef DEPS_BUILT
	rocq compile -Q ../transfer "" ../transfer/GotoElim.v
endif
	for f in $(SOURCES); do \
	  rocq compile -Q . "" $${f}_clight.v || exit 1; done
	for f in $(FILES); do rocq compile $(FLAGS) $$f.v || exit 1; done
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' .

%_clight.v: $(PATCHED)/%.c
	clightgen -normalize -I $(PATCHED) $(ZLIB_DEFINES) $< -o $@

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux *_clight.v
