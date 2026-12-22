/* A small whole program that calls a function from outside it.

   This file is ours, not zlib's.  zlib's inflate calls memcpy, which is
   not in zlib, and the contracts proven for inflate take a contract for
   memcpy as given.  This program is the smallest one with the same
   three things in it:

   - a call of memcpy;
   - a function from outside that no path reaches: never;
   - a function of its own that no path reaches and that VST refuses to
     start on, because it copies a structure: refused.  inflate_table is
     such a function for a program that has inflate in it.

   main copies four bytes and looks at the third.  It is 3, so the
   branch that calls never and refused is not taken.  That is known only
   from what memcpy does. */

#include <string.h>

struct pair { unsigned char a; unsigned char b; };

extern int never(int);

int refused(struct pair *p, struct pair *q) {
    *p = *q;
    return 0;
}

int main(void) {
    unsigned char src[4];
    unsigned char dst[4];
    struct pair x;
    struct pair y;

    src[0] = 1;
    src[1] = 2;
    src[2] = 3;
    src[3] = 4;
    memcpy(dst, src, 4);
    if (dst[2] != 3) {
        refused(&x, &y);
        return never(dst[2]);
    }
    return 0;
}
