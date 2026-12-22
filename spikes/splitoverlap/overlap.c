/* A structure copied onto a place that overlaps it in part.

   This file is ours, not zlib's.  The structure is zlib's `code`, an
   entry of a decoding table: four bytes, in fields of one, one and two.
   copy is the statement the split of ../structcopies is for.  main calls
   it with a destination two bytes after its source, so that the two
   overlap by two bytes.

   With SPLIT defined, copy is written as the split writes it: the three
   fields are loaded, and then stored.

   C leaves the copy without SPLIT undefined, and so does CompCert.  The
   copy with SPLIT is defined in both. */

struct code { unsigned char op; unsigned char bits; unsigned short val; };

unsigned short buf[3];

void copy(struct code *p, struct code *q) {
#ifdef SPLIT
    unsigned char op = q->op;
    unsigned char bits = q->bits;
    unsigned short val = q->val;
    p->op = op;
    p->bits = bits;
    p->val = val;
#else
    *p = *q;
#endif
}

int main(void) {
    buf[0] = 0x0201;
    buf[1] = 7;
    buf[2] = 9;
    copy((struct code *)&buf[1], (struct code *)&buf[0]);
    return buf[1] + buf[2];
}
