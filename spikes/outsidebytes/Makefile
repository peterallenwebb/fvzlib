# The four outside functions of the client that lets zlib make its
# state, assumed of the bytes of memory alone.  Needs the pinned
# toolchain, including VST, and the patched zlib tree: run `make check`
# at the top of the repository first.
#
#   make        prove, for any program, that a model of memcpy, a model
#               of memset, and a model of zcalloc and zcfree that keeps
#               the size of each block meet the contracts; prove that
#               what the models do can be done by functions with all
#               that CompCert assumes of an outside function; prove that
#               the client's hypothesis about its outside functions
#               follows from four hypotheses about bytes; state the
#               client's theorem with them; prove that a program with no
#               builtin statement calls only what it declares; prove
#               again, for such a program, that a verified program never
#               goes wrong, with one result asked only of the builtins
#               it declares; prove that its memory stays within a
#               pointer's reach if those builtins keep it there; state
#               the client's theorem with both; say what the hypothesis
#               that an inline call has one result asks; say what
#               VST's own hypothesis asks of an outside function, and
#               prove that of the four relations; prove again the
#               statements about executions of the claim for adler32.c
#               that are about its program, with one result asked only
#               of the builtins it declares; say what each check cost;
#               and check the axioms
#   make clean  remove build products
#
# The client is that of the spike named initclient, and its statement is
# proven there.  This builds that spike first with all it depends on,
# and proofs/lib.  Called from the top of the repository, as `make full`
# does, this is given DEPS_BUILT=1 and builds only its own files.
#
# Three files are made here and are not kept in the repository.
# Rebuilt.v and Ghost.v are copies of the files of those names in the
# spike named outsidealloc.  AfterCall.v is a copy of that spike's
# Split.v under another name, because a spike this one reads has a file
# named Split of its own.  The three are about any program.
#
# Declared.v, DeclaredSound.v and ReachSound.v were here until
# 2026-12-24.  They are now in proofs/lib, with OutsideSound.v.
#
# AdlerDeclared.v reads proofs/adler32_client, which `make proofs`
# builds.  This does not build it.
#
# This is exploratory and not part of `make check`.

ROOT  := ../..
FLAGS := -Q ../transfer "" -Q ../forwardjumps "" -Q ../structcopies "" \
         -Q ../inflatestep "" -Q ../needbits "" -Q ../headerbits "" \
         -Q ../lengths "" -Q ../storedcopy "" -Q ../storedblocks "" \
         -Q ../pieces "" -Q ../initclient "" -Q . "" \
         -Q $(ROOT)/proofs/lib fvzlib.proofs.lib \
         -Q $(ROOT)/proofs/adler32_client fvzlib.proofs.adler32_client \
         -Q $(ROOT)/proofs/adler32 fvzlib.proofs.adler32 \
         -Q $(ROOT)/spec/format fvzlib.format -Q $(ROOT)/spec/api fvzlib.api
FILES := Rebuilt Ghost AfterCall ExtSpec ExtNames BytesAt BytesData \
         AfterStore MemBytes SetGet AfterFresh SizedModel MemsetModel \
         MemcpyModel CanHold ModelsSay ClientBytes InlineDet ClientReach \
         MorePerm AdlerDeclared

.PHONY: all clean
all: Rebuilt.v Ghost.v AfterCall.v
ifndef DEPS_BUILT
	$(MAKE) -C $(ROOT)/proofs/lib
	$(MAKE) -C ../initclient
endif
	python3 -B $(ROOT)/tools/compile_each.py --flags '$(FLAGS)' $(FILES)
	python3 $(ROOT)/tools/check_axioms.py --flags '$(FLAGS)' \
	  --also $(ROOT)/audit/execution-axioms.txt .

Rebuilt.v: ../outsidealloc/Rebuilt.v
	cp ../outsidealloc/Rebuilt.v Rebuilt.v

Ghost.v: ../outsidealloc/Ghost.v
	cp ../outsidealloc/Ghost.v Ghost.v

AfterCall.v: ../outsidealloc/Split.v
	cp ../outsidealloc/Split.v AfterCall.v

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux Rebuilt.v Ghost.v AfterCall.v
