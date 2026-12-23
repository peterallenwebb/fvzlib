/* A small whole program that hands bytes to a function outside it.

   This file is ours, not zlib's.  It is alloc.c of the spike named
   outsidealloc with one call more: after the block is set to zero, it
   is handed to report, a function outside the program.  What report
   does with the bytes is not said.  The question is what can be said,
   in CompCert's words, of the bytes it is handed. */

typedef void *(*alloc_func)(void *opaque, unsigned items, unsigned size);
typedef void (*free_func)(void *opaque, void *address);

extern void *zcalloc(void *opaque, unsigned items, unsigned size);
extern void zcfree(void *opaque, void *ptr);
extern void *memset(void *dest, int c, unsigned long n);
extern void report(const unsigned char *p, unsigned long n);

struct stream {
    alloc_func zalloc;
    free_func zfree;
    void *opaque;
};

int main(void) {
    struct stream s;
    unsigned char *p;
    int r;

    s.zalloc = zcalloc;
    s.zfree = zcfree;
    s.opaque = 0;
    p = (unsigned char *)(*s.zalloc)(s.opaque, 1, 16);
    if (p == 0)
        return 1;
    memset(p, 0, 16);
    report(p, 16);
    r = p[3];
    (*s.zfree)(s.opaque, p);
    return r;
}
