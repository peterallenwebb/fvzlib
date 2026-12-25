# Analyses and transformations over Clight syntax trees, shared by the
# proofs.  Needs the pinned toolchain.  TickLogic, Soundness, OutsideSound,
# DeclaredSound, ReachSound and ReachDeclared need VST; the others need
# CompCert only.
# The files from EraseGlobals to EraseNeedsData are the second theorem
# about ticks, with what bounds the ticks and the steps.
#
#   make        compile
#   make clean  remove build products

FILES := Census Guard Ticks TickLogic Executions TickStatements TickBound \
         Soundness GuardSound ClightDeterminate Jumps JumpsSound \
         Reach Copies CopiesSound OutsideSound Declared DeclaredSound \
         ReachSound ReachDeclared EraseGlobals EraseExprs EraseFrames \
         EraseSound \
         TickCount StepCount EraseSteps EraseNeedsData

.PHONY: all clean
all:
	for f in $(FILES); do rocq compile -Q . fvzlib.proofs.lib $$f.v || exit 1; done

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux
