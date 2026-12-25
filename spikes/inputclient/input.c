/* A client of adler32.c that takes its input from outside the program,
   one byte at a time, in a loop.  Ours, not zlib's.

   next() answers a byte, 0 to 255, or a negative number when there is
   no more.  take() reads up to cap bytes into buf and answers how many.
   main() takes up to 4096 bytes and gives them to adler32_z.

   The loop is in take() and not in main(), because the theorem of
   proofs/lib/Soundness.v asks a main with no loop. */
#include "adler32.c"

extern int next(void);

uInt take(Bytef *buf, uInt cap) {
    uInt i = 0;
    int c;
    while (i < cap) {
        c = next();
        if (c < 0) break;
        buf[i] = (Bytef)c;
        i++;
    }
    return i;
}

int main(void) {
    Bytef data[4096];
    uInt n;
    uLong sum;
    n = take(data, 4096);
    sum = adler32_z(1L, data, n);
    return 0;
}
