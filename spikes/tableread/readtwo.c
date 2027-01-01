/* inftrees.c, read as zlib compiles it, with a main after it.

   main asks inflate_table for two tables, one after the other in one
   array of 1,444 entries, as inflate does for a block with its own
   codes: first a literal and length code, with a root of 9 bits, and
   then a distance code, with a root of 6 bits, where the first table
   ended.

   The literal and length code has eleven symbols, of lengths 1 to 9
   and two of length 10.  Its two longest codes do not fit the first
   table: the entry for nine one bits links to a second table of two
   entries.  The distance code has two symbols, each of length 1.

   Then main reads back what the function is said to have done: what
   each call returned, the two roots, where the pointer stands, the
   link, the two entries the link leads to, and the two entries of the
   distance table.  It returns 0 if all of that is as the model of the
   tables has it, and the number of the first thing that is not, if any
   is not. */
#include "inftrees.c"

int main(void)
{
    unsigned short llens[11];
    unsigned short dlens[2];
    unsigned short work[11];
    code table[1444];
    code *next;
    const code *lencode;
    const code *distcode;
    unsigned lenbits;
    unsigned distbits;
    int ret;

    llens[0] = 1;
    llens[1] = 2;
    llens[2] = 3;
    llens[3] = 4;
    llens[4] = 5;
    llens[5] = 6;
    llens[6] = 7;
    llens[7] = 8;
    llens[8] = 9;
    llens[9] = 10;
    llens[10] = 10;
    dlens[0] = 1;
    dlens[1] = 1;
    next = table;
    lencode = next;
    lenbits = 9;
    ret = inflate_table(LENS, llens, 11, &next, &lenbits, work);
    if (ret != 0) return 1;
    distcode = next;
    distbits = 6;
    ret = inflate_table(DISTS, dlens, 2, &next, &distbits, work);
    if (ret != 0) return 2;
    if (lenbits != 9) return 3;
    if (distbits != 1) return 4;
    if (distcode != table + 514) return 5;
    if (next != table + 516) return 6;
    if (lencode[511].op != 1) return 7;
    if (lencode[511].bits != 9) return 8;
    if (lencode[511].val != 512) return 9;
    if (lencode[lencode[511].val].op != 0) return 10;
    if (lencode[lencode[511].val].bits != 1) return 11;
    if (lencode[lencode[511].val].val != 9) return 12;
    if (lencode[lencode[511].val + 1].op != 0) return 13;
    if (lencode[lencode[511].val + 1].bits != 1) return 14;
    if (lencode[lencode[511].val + 1].val != 10) return 15;
    if (distcode[0].op != 16) return 16;
    if (distcode[0].bits != 1) return 17;
    if (distcode[0].val != 1) return 18;
    if (distcode[1].op != 16) return 19;
    if (distcode[1].bits != 1) return 20;
    if (distcode[1].val != 2) return 21;
    return 0;
}
