/* zlib's decoder, with every copy of a table entry written field by
   field, to be run in CompCert's interpreter.  The interpreter stops
   with "Undefined behavior" where a value that was never written is
   stored, which is what such a copy does with an entry never written.

   The decoder is the copy that rewrite.py makes, and the streams are
   those gen.py makes.  Each stream is decoded four ways: by inflate, fed
   whole and then a byte at a time with seven bytes of room, and by
   inflateBack, fed whole and then a byte at a time.  A byte at a time,
   the decoding stays in inflate and inflateBack, where the copies are.

   Each run has memory of its own, a variable of the function run_*, so
   that nothing a run before it wrote is there to be read.

   FIRST and LAST choose the streams.  The interpreter keeps what freed
   memory held, so a single run over all of them would not fit. */
#define Z_SOLO
#define NO_GZIP
#define NO_MEMCPY
#include "zutil.c"
#include "adler32.c"
#include "inftrees.c"
#include "inffast.c"
#include "inflate.c"
#undef PULLBYTE
#undef NEEDBITS
#undef RESTORE
#undef LOAD
#undef INITBITS
#undef DROPBITS
#undef BYTEBITS
#undef BITS
#include "infback.c"
#include <stdio.h>
#ifndef CASES_H
#define CASES_H "cases.h"
#endif
#include CASES_H

#define OUTSIZE 16384
#define MEMSIZE 70000

struct pool { unsigned char *base; unsigned long used; unsigned long size; };

static voidpf pool_alloc(voidpf opaque, uInt items, uInt size) {
    struct pool *p = (struct pool *)opaque;
    unsigned long n = ((unsigned long)items * size + 15UL) & ~15UL;
    voidpf r;
    if (p->used + n > p->size) return 0;
    r = p->base + p->used;
    p->used += n;
    return r;
}

static void pool_free(voidpf opaque, voidpf addr) { (void)opaque; (void)addr; }

static int same(const struct tcase *c, const unsigned char *out, unsigned long n) {
    unsigned i;
    if (n != c->wantlen) return 0;
    for (i = 0; i < c->wantlen; i++)
        if (out[i] != c->want[i]) return 0;
    return 1;
}

/* inflate.  A result of 0 is "the stream ended and the output is as
   wanted"; 50 and up is zlib's return value plus 60. */
static int run_inflate(const struct tcase *c, int piecewise) {
    unsigned char mem[MEMSIZE];
    unsigned char out[OUTSIZE];
    z_stream s;
    struct pool p;
    int ret;
    p.base = mem; p.used = 0; p.size = MEMSIZE;
    s.zalloc = pool_alloc; s.zfree = pool_free; s.opaque = &p;
    s.next_in = (z_const Bytef *)c->in; s.avail_in = 0;
    s.next_out = out; s.avail_out = 0;
    ret = inflateInit2(&s, c->wbits);
    if (ret != Z_OK) return 40;
    if (piecewise) {
        unsigned fed = 0;
        for (;;) {
            if (s.avail_in == 0 && fed < c->inlen) { s.avail_in = 1; fed++; }
            if (s.avail_out == 0) {
                unsigned room = OUTSIZE - (unsigned)s.total_out;
                s.avail_out = room < 7 ? room : 7;
            }
            ret = inflate(&s, Z_NO_FLUSH);
            if (ret != Z_OK) break;
        }
    } else {
        s.avail_in = c->inlen; s.avail_out = OUTSIZE;
        ret = inflate(&s, Z_FINISH);
    }
    if (ret == Z_STREAM_END && c->strict) return same(c, out, s.total_out) ? 0 : 41;
    return 60 + ret;
}

struct feed { const struct tcase *c; unsigned at; int piecewise; };
struct sink { unsigned char *out; unsigned long n; };

static unsigned feed_in(void *desc, z_const unsigned char **buf) {
    struct feed *f = (struct feed *)desc;
    unsigned n = f->c->inlen - f->at;
    if (f->piecewise && n > 1) n = 1;
    *buf = (z_const unsigned char *)(f->c->in + f->at);
    f->at += n;
    return n;
}

static int sink_out(void *desc, unsigned char *buf, unsigned len) {
    struct sink *k = (struct sink *)desc;
    unsigned i;
    if (k->n + len > OUTSIZE) return 1;
    for (i = 0; i < len; i++) k->out[k->n + i] = buf[i];
    k->n += len;
    return 0;
}

/* inflateBack, on raw streams only. */
static int run_back(const struct tcase *c, int piecewise) {
    unsigned char mem[MEMSIZE];
    unsigned char out[OUTSIZE];
    unsigned char window[32768];
    z_stream s;
    struct pool p;
    struct feed f;
    struct sink k;
    int ret;
    p.base = mem; p.used = 0; p.size = MEMSIZE;
    s.zalloc = pool_alloc; s.zfree = pool_free; s.opaque = &p;
    s.next_in = 0; s.avail_in = 0;
    ret = inflateBackInit(&s, 15, window);
    if (ret != Z_OK) return 40;
    f.c = c; f.at = 0; f.piecewise = piecewise;
    k.out = out; k.n = 0;
    ret = inflateBack(&s, feed_in, &f, sink_out, &k);
    if (ret == Z_STREAM_END && c->strict) return same(c, out, k.n) ? 0 : 41;
    return 60 + ret;
}

#ifndef FIRST
#define FIRST 0
#endif
#ifndef LAST
#define LAST NCASES
#endif

/* One line for each stream: its name and the four results.  For a valid
   stream each is 0.  For a damaged one each is zlib's return value plus
   60, and the two ways of feeding must agree. */
int main(void) {
    int i, bad = 0;
    for (i = FIRST; i < LAST && i < NCASES; i++) {
        int r[4];
        r[0] = run_inflate(&cases[i], 0);
        r[1] = run_inflate(&cases[i], 1);
        r[2] = cases[i].wbits < 0 ? run_back(&cases[i], 0) : 0;
        r[3] = cases[i].wbits < 0 ? run_back(&cases[i], 1) : 0;
        printf("%s: %d %d %d %d\n", cases[i].name, r[0], r[1], r[2], r[3]);
        if (cases[i].strict ? (r[0] || r[1] || r[2] || r[3])
                            : (r[0] != r[1] || r[2] != r[3]))
            bad = 1;
    }
    return bad;
}
