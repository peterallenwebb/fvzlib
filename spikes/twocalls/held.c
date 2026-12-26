/* What pristine zlib holds between two calls, against Held.v.

   Held.v says what the stream and its state hold when some of the first
   five bytes of a stored block have been read.  PieceProof.v proves
   that inflate keeps to it, for inflate as clightgen translates it and
   as two transformations change it.  This program runs zlib as it is
   built, and looks at the same fields.

   A zlib stream is started and its two header bytes are given in a
   call, which leaves the decoder at the start of a block.  Then the
   five bytes are given in every way of cutting them, sixteen in all.
   Each piece is in a buffer of its own, of exactly its size, which is
   freed as soon as the call returns.  After each call the fields are
   compared with what Held.v says for the bytes read so far, and the
   answer and the counters with what the contract says.

   The formulas of Held.v are written again here by hand.  That they
   are the same as the Rocq is by reading, and is not checked.

   It prints the number of calls checked, and fails if one differs.
   Built with PLANTED it holds a difference on purpose, and has to
   fail. */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "zutil.h"
#include "inftrees.h"
#include "inflate.h"

/* Held.v, by the number k of the five bytes d that have been read. */
static int mode_after(int k) {
    return k == 0 ? 16191 : k == 5 ? 16195 : 16193;
}
static int last_after(const unsigned char *d, int k) {
    return k == 0 ? 0 : d[0] & 1;
}
static unsigned long hold_after(const unsigned char *d, int k) {
    unsigned long v = 0;
    int i;
    if (k == 0 || k == 5)
        return 0;
    for (i = k - 1; i >= 1; i--)
        v = v * 256 + d[i];
    return v;
}
static int bits_after(int k) {
#ifdef PLANTED
    /* A difference planted on purpose: the header counted as held.  The
       Makefile builds the program this way too, and it has to fail. */
    return k == 0 || k == 5 ? 0 : 8 * k;
#else
    return k == 0 || k == 5 ? 0 : 8 * (k - 1);
#endif
}

static long calls = 0, differs = 0;

static void differ(const char *what, long got, long want,
                   const unsigned char *d, int k, int cuts, int flush) {
    differs++;
    if (differs <= 20)
        printf("DIFFERS: %s is %ld, not %ld: bytes %02x %02x %02x %02x %02x,"
               " %d read, cuts %d, flush %d\n",
               what, got, want, d[0], d[1], d[2], d[3], d[4], k, cuts, flush);
}

/* The state after k of the bytes d, as Held.v has it. */
static void held(z_stream *z, const unsigned char *d, int k, int cuts,
                 int flush) {
    struct inflate_state *s = (struct inflate_state *)z->state;
    if ((int)s->mode != mode_after(k))
        differ("mode", (long)s->mode, mode_after(k), d, k, cuts, flush);
    if (s->last != last_after(d, k))
        differ("last", s->last, last_after(d, k), d, k, cuts, flush);
    if (s->hold != hold_after(d, k))
        differ("hold", (long)s->hold, (long)hold_after(d, k), d, k, cuts,
               flush);
    if ((int)s->bits != bits_after(k))
        differ("bits", (long)s->bits, bits_after(k), d, k, cuts, flush);
    if (k == 5 && s->length != (unsigned)(d[1] + 256 * d[2]))
        differ("length", (long)s->length, d[1] + 256 * d[2], d, k, cuts,
               flush);
    if (s->wsize != 0)
        differ("wsize", (long)s->wsize, 0, d, k, cuts, flush);
}

/* The five bytes d, cut after byte i where bit i of cuts is set. */
static void run(const unsigned char *d, int cuts, int flush) {
    static unsigned char head[2] = { 0x78, 0x01 };
    unsigned char out[8];
    z_stream z;
    int k = 0, ret;

    memset(&z, 0, sizeof z);
    if (inflateInit(&z) != Z_OK) {
        printf("DIFFERS: inflateInit failed\n");
        differs++;
        return;
    }
    z.next_out = out;
    z.avail_out = sizeof out;
    z.next_in = head;
    z.avail_in = 2;
    ret = inflate(&z, Z_NO_FLUSH);
    if (ret != Z_OK || z.avail_in != 0)
        differ("the answer to the header", ret, Z_OK, d, 0, cuts, flush);
    held(&z, d, 0, cuts, flush);

    while (k < 5) {
        int n = 1;
        unsigned char *piece;
        while (k + n < 5 && !(cuts >> (k + n - 1) & 1))
            n++;
        piece = malloc((size_t)n);
        if (piece == NULL) {
            printf("DIFFERS: no memory\n");
            differs++;
            break;
        }
        memcpy(piece, d + k, (size_t)n);
        z.next_in = piece;
        z.avail_in = (unsigned)n;
        ret = inflate(&z, flush);
        calls++;
        k += n;
        if (ret != Z_OK)
            differ("the answer", ret, Z_OK, d, k, cuts, flush);
        if (z.avail_in != 0)
            differ("avail_in", (long)z.avail_in, 0, d, k, cuts, flush);
        if (z.next_in != piece + n)
            differ("next_in", (long)(z.next_in - piece), n, d, k, cuts,
                   flush);
        if (z.total_in != (uLong)(2 + k))
            differ("total_in", (long)z.total_in, 2 + k, d, k, cuts, flush);
        if (z.avail_out != sizeof out || z.total_out != 0)
            differ("total_out", (long)z.total_out, 0, d, k, cuts, flush);
        if (z.next_out != out)
            differ("next_out", (long)(z.next_out - out), 0, d, k, cuts,
                   flush);
        if (z.data_type != bits_after(k) + 64 * last_after(d, k))
            differ("data_type", z.data_type,
                   bits_after(k) + 64 * last_after(d, k), d, k, cuts, flush);
        held(&z, d, k, cuts, flush);
        /* The piece is gone before the next call. */
        free(piece);
        z.next_in = NULL;
    }
    inflateEnd(&z);
}

int main(void) {
    /* Every flush the contract allows that zlib.h names: all but
       Z_FINISH and Z_TREES. */
    static const int flushes[5] = { Z_NO_FLUSH, Z_PARTIAL_FLUSH,
                                    Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_BLOCK };
    static const unsigned lens[6] = { 1, 2, 0x00ff, 0x0100, 0x1234, 0xffff };
    int h, l, cuts, f;

    /* Every header of a stored block: bits 1 and 2 are 0. */
    for (h = 0; h < 256; h++) {
        if (h & 6)
            continue;
        for (l = 0; l < 6; l++) {
            unsigned char d[5];
            d[0] = (unsigned char)h;
            d[1] = (unsigned char)(lens[l] & 255);
            d[2] = (unsigned char)(lens[l] >> 8);
            d[3] = (unsigned char)(~lens[l] & 255);
            d[4] = (unsigned char)((~lens[l] >> 8) & 255);
            for (cuts = 0; cuts < 16; cuts++)
                for (f = 0; f < 5; f++)
                    run(d, cuts, flushes[f]);
        }
    }
    if (differs) {
        printf("held: ERROR %ld differences in %ld calls\n", differs, calls);
        return 1;
    }
    printf("held: %ld calls of pristine zlib checked against Held.v, "
           "none differs\n", calls);
    return 0;
}
