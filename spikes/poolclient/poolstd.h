/* The pool of pool.h as the program's own malloc and free.  Ours, not
   zlib's.

   A program that includes this defines the two itself, so every call
   of malloc and free in it goes to the pool, which is part of the
   program.  Nothing is renamed and no line of the caller changes.

   Not ISO C.  malloc and free are names the C standard keeps for the
   library, and a program may not define them.  CompCert translates the
   program all the same, and the proofs are about what it gives. */
#include "pool.h"

void *malloc(unsigned long n) {
    if (n > 0xffffffffUL) return 0;
    return my_alloc(0, 1, (unsigned)n);
}

void free(void *p) {
    if (p != 0) my_free(0, p);
}
