/* Make Deflate streams whose copies reach back a chosen distance, with
   pristine zlib's own deflate.  The data is random bytes of a length
   L, then parts of them again, so that the copies are from about L
   back.  Given `raw`, raw Deflate made with the 32K window; given
   `zlib`, zlib streams whose header names the smallest window that
   holds the distance, and the same with the 32K window.

   Prints one line for each: a name and the bytes in hexadecimal. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "zlib.h"

static unsigned char data[1 << 18], comp[1 << 19];

static unsigned long fill(unsigned L, unsigned seed) {
    unsigned i, s = seed, n = 0;
    for (i = 0; i < L; i++) {
        s = s * 1103515245u + 12345u;
        data[n++] = (unsigned char)(s >> 16);
    }
    memcpy(data + n, data, L / 2); n += L / 2;          /* from L back */
    for (i = 0; i < L / 3; i++) {
        s = s * 1103515245u + 12345u;
        data[n++] = (unsigned char)(s >> 16);
    }
    {                                    /* from further back than L */
        unsigned len = L / 4 < 300 ? L / 4 : 300;
        memcpy(data + n, data + L / 4, len); n += len;
    }
    return n;
}

static void one(const char *kind, unsigned L, int level, int bits) {
    z_stream d;
    unsigned long n = fill(L, L * 7u + (unsigned)level), i;
    memset(&d, 0, sizeof d);
    if (deflateInit2(&d, level, Z_DEFLATED, bits, 9, Z_DEFAULT_STRATEGY) != Z_OK) exit(1);
    d.next_in = data; d.avail_in = (unsigned)n;
    d.next_out = comp; d.avail_out = sizeof comp;
    if (deflate(&d, Z_FINISH) != Z_STREAM_END) exit(1);
    deflateEnd(&d);
    printf("%s-L%u-v%d-b%d ", kind, L, level, bits < 0 ? -bits : bits);
    for (i = 0; i < d.total_out; i++) printf("%02x", comp[i]);
    printf("\n");
}

int main(int argc, char **argv) {
    static const unsigned Ls[] = {100, 250, 256, 258, 300, 400, 510, 512, 520,
        700, 1000, 1024, 1300, 2048, 2100, 4000, 4096, 5000, 8192, 9000,
        16384, 17000, 30000, 32000};
    static const int levels[] = {1, 6, 9};
    unsigned a, b;
    int raw;
    if (argc != 2) return 2;
    raw = strcmp(argv[1], "raw") == 0;
    for (a = 0; a < sizeof Ls / sizeof *Ls; a++)
        for (b = 0; b < 3; b++) {
            if (raw) one("raw", Ls[a], levels[b], -15);
            else {
                int w = 9;
                while (w < 15 && (1u << w) < Ls[a] + 262 + 1) w++;
                one("zlib", Ls[a], levels[b], w);
                if (w < 15) one("zlib", Ls[a], levels[b], 15);
            }
        }
    return 0;
}
