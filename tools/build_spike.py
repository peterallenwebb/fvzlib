#!/usr/bin/env python3
"""Build one spike, and say how long it took and how much memory it held.

`make spikes` builds spikes side by side.  The proofs of some need much
memory, and a machine with 16 GB, which the one in continuous integration
is, cannot hold two of those at once.  So the Makefile names them in
SPIKE_HEAVY, and on a machine without memory to spare it builds them one
at a time.

This builds a spike's own files, `make -C spikes/NAME DEPS_BUILT=1`, and
prints one line:

  spike: spikes/NAME: 377 seconds, 9672 MB at most

The memory is the most that any one process of the build held.

It also keeps SPIKE_HEAVY true.  A spike that held more than LIMIT_MB and
was not given --heavy fails: it has to be named there before two like it
are built at once.  That holds on every machine.

Usage: tools/build_spike.py NAME [--heavy]
"""
import pathlib
import resource
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
# Above this a spike has to be named in SPIKE_HEAVY.  On 2026-12-19 the
# spikes not named there held at most 3523 MB, and those named at least
# 4514 MB.  The limit was 5500 until that day, when the owner had it
# tightened so that a proof of middling size is not built beside the
# largest.
LIMIT_MB = 4000


def main():
    args = sys.argv[1:]
    heavy = "--heavy" in args
    names = [a for a in args if a != "--heavy"]
    if len(names) != 1:
        sys.exit(__doc__)
    name = names[0]
    began = time.time()
    status = subprocess.call(
        ["make", "-C", str(ROOT / "spikes" / name), "DEPS_BUILT=1"])
    seconds = round(time.time() - began)
    # Linux gives the peak of the largest child, in kilobytes.
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024
    if status:
        print(f"spike: ERROR spikes/{name} did not build")
        return 1
    print(f"spike: spikes/{name}: {seconds} seconds, {peak} MB at most",
          flush=True)
    if peak > LIMIT_MB and not heavy:
        print(f"spike: ERROR spikes/{name} held {peak} MB, more than "
              f"{LIMIT_MB} MB, and SPIKE_HEAVY in the Makefile does not "
              "name it.  Spikes named there are kept apart where memory "
              "is short.")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
