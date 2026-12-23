/* A small whole program that gets memory from a function outside it.

   This file is ours, not zlib's.  zlib's inflateInit2_ asks for its
   state through a function pointer kept in the stream, sets the state
   to zero with memset, and inflateEnd gives it back through another.
   When the stream's pointers are left null the two functions are zlib's
   own zcalloc and zcfree, which a program made of inflate.c alone has
   to take from outside.  This program is the smallest one that does the
   same four things. */

typedef void *(*alloc_func)(void *opaque, unsigned items, unsigned size);
typedef void (*free_func)(void *opaque, void *address);

extern void *zcalloc(void *opaque, unsigned items, unsigned size);
extern void zcfree(void *opaque, void *ptr);
extern void *memset(void *dest, int c, unsigned long n);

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
    r = p[3];
    (*s.zfree)(s.opaque, p);
    return r;
}
