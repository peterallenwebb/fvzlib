/* A small whole program with a switch whose last case runs off its end,
   for the theorem about a break at the end of a switch.

   This file is ours, not zlib's.  choose has the shape of the switch in
   zlib's inflate_table: two cases that end with a break, and a last
   case that does not.  main calls it once for each case.

   choose stores the value to match in *out and returns which table of
   base values is chosen. */

unsigned choose(unsigned kind, unsigned *out) {
    unsigned base = 0;
    unsigned match = 0;

    switch (kind) {
    case 0:
        match = 20;
        break;
    case 1:
        base = 1;
        match = 257;
        break;
    case 2:
        base = 2;
    }
    *out = match;
    return base;
}

int main(void) {
    unsigned match;
    unsigned base;

    base = choose(0, &match);
    base = choose(1, &match);
    base = choose(2, &match);
    return 0;
}
