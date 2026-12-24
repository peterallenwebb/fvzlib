# Analyses and transformations over Clight syntax trees, shared by the
# proofs.  Needs the pinned toolchain.  TickLogic, Soundness, OutsideSound,
# DeclaredSound and ReachSound need VST; the others need CompCert only.
#
#   make        compile
#   make clean  remove build products

FILES := Census Guard Ticks TickLogic Executions TickStatements TickBound \
         Soundness GuardSound ClightDeterminate Jumps JumpsSound \
         Reach Copies CopiesSound OutsideSound Declared DeclaredSound \
         ReachSound

.PHONY: all clean
all:
	for f in $(FILES); do rocq compile -Q . fvzlib.proofs.lib $$f.v || exit 1; done

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
