/* inftrees.c, read as zlib compiles it, with a main after it.

   main asks inflate_table for the table of a distance code of two
   symbols, each of length 1, with the room zlib keeps for a distance
   code, 592 entries.  That is the kind of code whose case is the last
   of the function's switch, and runs off its end.

   Then it reads back what the function is said to have done: what it
   returned, the root, where the pointer stands, and the two entries.
   It returns 0 if all of that is as the model of the tables has it,
   and the number of the first thing that is not, if any is not. */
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
    if (ret != 0) return 1;
    if (bits != 1) return 2;
    if (next != table + 2) return 3;
    if (table[0].op != 16) return 4;
    if (table[0].bits != 1) return 5;
    if (table[0].val != 1) return 6;
    if (table[1].op != 16) return 7;
    if (table[1].bits != 1) return 8;
    if (table[1].val != 2) return 9;
    return 0;
}
