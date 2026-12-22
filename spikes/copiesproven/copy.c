/* A small whole program that copies a structure in the three ways zlib
   does.

   This file is ours, not zlib's.  The structure is zlib's `code`, an
   entry of a decoding table.  pass copies one from a place given by a
   pointer into a variable, as inflate fills `here` from a table; from
   that variable into another, as inflate keeps `last`; and from a
   variable to a place given by a pointer, as inflate_table fills a
   table.  main calls it once. */

struct code { unsigned char op; unsigned char bits; unsigned short val; };

unsigned short pass(struct code *src, struct code *dst) {
    struct code here;
    struct code last;

    here = *src;
    last = here;
    *dst = last;
    return last.val;
}

int main(void) {
    struct code a;
    struct code b;

    a.op = 1;
    a.bits = 2;
    a.val = 3;
    pass(&a, &b);
    return 0;
}
