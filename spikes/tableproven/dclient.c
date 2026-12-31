/* inftrees.c, read as zlib compiles it, with a main after it.

   main asks inflate_table for the table of a distance code of two
   symbols, each of length 1, with the room zlib keeps for a distance
   code, 592 entries.  That is the kind of code whose case is the last
   of the function's switch, and runs off its end. */
#include "inftrees.c"

int main(void)
{
    unsigned short lens[2];
    unsigned short work[2];
    code table[592];
    code *next;
    unsigned bits;
    int ret;

    lens[0] = 1;
    lens[1] = 1;
    next = table;
    bits = 6;
    ret = inflate_table(DISTS, lens, 2, &next, &bits, work);
    return ret;
}
