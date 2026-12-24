/* An allocator written in C, to be part of the program that uses it.
   This file is ours, not zlib's.

   It is a pool of NCELLS cells of CELLW words each (a word is 8 bytes)
   and a list of the cells given back.  Every request gets a whole
   cell, so any request of up to CELLW * 8 bytes can be served, and up
   to NCELLS blocks can be out at once.  pool_out counts them.
   my_alloc and my_free have the shape of zlib's alloc_func and
   free_func.  Nothing outside the program is called.  It declares no
   struct, so a program that includes it keeps the struct definitions
   it had.

   The design is that of the allocator in "Verifiable C" (Software
   Foundations vol. 5, chapter VSU_stdlib2); the code is ours.

   Not ISO C.  The cells are an array of long, and a caller reads and
   writes them through other types.  CompCert gives that a meaning and
   the proofs are about CompCert's; the C standard's rule of effective
   types does not allow it. */

#ifndef CELLW
#define CELLW 2
#endif
#ifndef NCELLS
#define NCELLS 4
#endif

long pool[NCELLS * CELLW];      /* the cells not yet handed out, in order */
int pool_index = 0;             /* how many cells have been taken from pool */
void *freelist = 0;             /* the cells given back; each holds the next in its first word */
unsigned pool_out = 0;          /* how many blocks are out */

void *my_alloc(void *opaque, unsigned items, unsigned size) {
    void *p;
    int i;
    if (items * size > CELLW * 8u) return 0;
    p = freelist;
    if (p != 0) {
        freelist = *(void **)p;
        pool_out = pool_out + 1;
        return p;
    }
    i = pool_index;
    if (i < NCELLS) {
        p = (void *)(pool + i * CELLW);
        pool_index = i + 1;
        pool_out = pool_out + 1;
        return p;
    }
    return 0;
}

void my_free(void *opaque, void *ptr) {
    *(void **)ptr = freelist;
    freelist = ptr;
    pool_out = pool_out - 1;
}
