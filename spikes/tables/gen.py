#!/usr/bin/env python3
"""Lists of code lengths for inflate_table, the same every time.

Each line is `NAME TYPE BITS L0,L1,...`.  The lists are of the three
kinds that zlib builds tables for, with the numbers of symbols that
inflate gives: 19 code-length symbols, 257 to 286 symbols for literals
and lengths, and 1 to 30 for distances; and the two fixed codes, of 288
and 32 symbols.  No length is above 15.  Most are complete codes.  Some
are made over-subscribed or incomplete, some are drawn at random, and
some have one symbol, two, or none.  The four codes of FinalExamples.v
are among them: the two that need all the room zlib allows, and the two
that need two entries more.

Not every list is one that inflate's own calls pass.  Those that are
not test the builder, and test.py counts them apart:

  - the root is the one inflate asks for, 7, 9 or 6, in four cases of
    five, and another from 1 to 10 in the rest; and some distance codes
    are given at roots 7 to 9, which need more room than zlib allows a
    distance table;
  - a code-length list is drawn with lengths of at most 7 bits, as
    inflate reads them from three bits each, but a list made
    incomplete may have one length of 8;
  - a list for literals and lengths may have no code for symbol 256,
    the end of a block, which inflate refuses before it calls.

Usage: gen.py COUNT
"""
import pathlib, random, re, sys
rng = random.Random("tables-1")
out = []
def emit(name, ty, bits, lens):
    out.append(f"{name} {ty} {bits} {','.join(map(str, lens))}")

def complete(n_syms, max_len, rng):
    """Lengths of a complete code on at most n_syms symbols."""
    depths = [0]
    while True:
        can = [i for i, d in enumerate(depths) if d < max_len]
        if not can or len(depths) >= n_syms or (len(depths) > 1 and rng.random() < 0.02):
            break
        # split deep leaves more often, to get long codes
        i = max(rng.sample(can, min(len(can), rng.choice([1, 1, 2, 4]))), key=lambda j: depths[j])
        d = depths.pop(i)
        depths += [d + 1, d + 1]
    return depths

def place(depths, n, rng):
    lens = [0] * n
    for s, d in zip(rng.sample(range(n), len(depths)), depths):
        lens[s] = d
    return lens

KINDS = [("codes", 19, 7, 7), ("lens", 286, 15, 9), ("dists", 30, 15, 6)]
count = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
for i in range(count):
    ty, n_max, max_len, bits = rng.choice(KINDS)
    if ty == "lens":
        n = rng.randint(257, 286)
    elif ty == "dists":
        n = rng.randint(1, 30)
    else:
        n = 19
    how = rng.choice(["complete"] * 6 + ["over", "under", "random", "single", "one-long", "none", "two"])
    ml = max_len if rng.random() < 0.8 else rng.randint(1, max_len)
    if how in ("complete", "over", "under"):
        depths = complete(rng.randint(2, n) if n >= 2 else 1, ml, rng)
        if len(depths) > n:
            depths = [1, 1] if n >= 2 else [1]
        if depths == [0]:
            depths = [1]
        lens = place(depths, n, rng)
        if how != "complete":
            used = [s for s in range(n) if lens[s]]
            s = rng.choice(used)
            if how == "over":
                lens[s] = max(1, lens[s] - 1) if rng.random() < 0.5 else lens[s]
                free = [t for t in range(n) if not lens[t]]
                if free:
                    lens[rng.choice(free)] = rng.randint(1, ml)
            else:
                lens[s] = min(15, lens[s] + 1) if rng.random() < 0.5 else 0
    elif how == "random":
        lens = [rng.choice([0, 0, rng.randint(0, ml)]) for _ in range(n)]
    elif how == "single":
        lens = [0] * n; lens[rng.randrange(n)] = 1
    elif how == "one-long":
        lens = [0] * n; lens[rng.randrange(n)] = rng.randint(2, max(2, ml))
    elif how == "none":
        lens = [0] * n
    else:
        lens = [0] * n
        for s in rng.sample(range(n), min(2, n)):
            lens[s] = 1
    # the root zlib asks for, or for one case in five another
    b = bits if rng.random() < 0.8 else rng.randint(1, 10)
    emit(f"{ty}-{how}-{i}", ty, b, lens)
# distance codes at roots that zlib does not ask for, with deep codes:
# tables between the room for distances and the room for lengths
for i in range(max(20, count // 20)):
    depths = complete(30, 15, rng)
    emit(f"dists-deep-{i}", "dists", rng.choice([7, 8, 9, 9, 9]), place(depths, 30, rng))
# two chains to the longest length: at root 9 two tables of 64 entries
# under the root's 512, which is more than the room for distances and
# less than the room for lengths
chains = list(range(2, 16)) + [15]
for i in range(6):
    emit(f"dists-chains-{i}", "dists", [9, 9, 8, 7, 6, 5][i], place(chains + chains, 30, rng))
    emit(f"lens-chains-{i}", "lens", [9, 9, 8, 7, 6, 5][i], place(chains + chains, 286, rng))
# the codes of FinalExamples.v, as that file has them
examples = (pathlib.Path(__file__).resolve().parent / "FinalExamples.v").read_text()
for which, ty, bits in (("852", "lens", 9), ("592", "dists", 6),
                        ("854", "lens", 9), ("594", "dists", 6)):
    found = re.search(r"Definition needs_%s_lens : list nat :=\s*\[([^\]]*)\]" % which,
                      examples)
    emit(f"{ty}-needs-{which}", ty, bits, [int(x) for x in found.group(1).split(";")])
# the fixed codes
emit("lens-fixed", "lens", 9, [8] * 144 + [9] * 112 + [7] * 24 + [8] * 8)
emit("dists-fixed", "dists", 5, [5] * 32)
sys.stdout.write("\n".join(out) + "\n")
