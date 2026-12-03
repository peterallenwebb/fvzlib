/* Make Deflate test vectors with zlib's own compressor.
 *
 * Each vector is some data and a raw Deflate stream that zlib's deflate()
 * made from it.  The program prints them as a Rocq file, which is kept as
 * spec/format/DeflateVectors.v.  The reference decoder is then run on each
 * stream in spec/format/DeflateDecodeTests.v.
 *
 * Before printing a vector the program has zlib's inflate() decode the
 * stream and requires the data back, with all of the stream used.
 *
 * `make differential` builds this against zlib as released, as patched,
 * and as patched with the address and undefined-behavior checkers, and
 * requires each to print the kept file, byte for byte.
 *
 * To make the file again after a change here, inside the toolchain
 * container and after `make differential` has built the libraries:
 *
 *   cc -I build/differential/pristine tests/differential/deflate_vectors.c \
 *      build/differential/pristine/libz.a -o build/deflate_vectors
 *   build/deflate_vectors > spec/format/DeflateVectors.v
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "zlib.h"

#define MAX_DATA 8192
#define MAX_STREAM 16384

static void fail(const char *name, const char *what) {
    fprintf(stderr, "deflate_vectors: %s: %s\n", name, what);
    exit(1);
}

static void print_list(const char *name, const char *kind,
                       const unsigned char *bytes, size_t count) {
    size_t i;
    printf("Definition %s_%s : list Z :=\n  [", name, kind);
    for (i = 0; i < count; i++) {
        if (i > 0) printf(i % 16 == 0 ? ";\n   " : "; ");
        printf("%u", bytes[i]);
    }
    printf("].\n\n");
}

/* Compress `count` bytes as a raw Deflate stream.  If `cut` is not zero,
 * the first `cut` bytes are given with Z_FULL_FLUSH, so that the stream
 * has more than one block and an empty stored block in the middle. */
static void vector(const char *name, const char *what,
                   const unsigned char *data, size_t count,
                   int level, int strategy, size_t cut) {
    static unsigned char stream[MAX_STREAM], back[MAX_DATA];
    z_stream z;
    size_t used;
    int ret;

    if (count > MAX_DATA) fail(name, "too much data");
    memset(&z, 0, sizeof z);
    if (deflateInit2(&z, level, Z_DEFLATED, -15, 8, strategy) != Z_OK)
        fail(name, "deflateInit2");
    z.next_in = (unsigned char *)data;
    z.next_out = stream;
    z.avail_out = sizeof stream;
    if (cut != 0) {
        z.avail_in = (uInt)cut;
        if (deflate(&z, Z_FULL_FLUSH) != Z_OK || z.avail_in != 0)
            fail(name, "deflate with Z_FULL_FLUSH");
    }
    z.avail_in = (uInt)(count - cut);
    if (deflate(&z, Z_FINISH) != Z_STREAM_END) fail(name, "deflate");
    used = z.total_out;
    deflateEnd(&z);

    memset(&z, 0, sizeof z);
    if (inflateInit2(&z, -15) != Z_OK) fail(name, "inflateInit2");
    z.next_in = stream;
    z.avail_in = (uInt)used;
    z.next_out = back;
    z.avail_out = sizeof back;
    ret = inflate(&z, Z_FINISH);
    if (ret != Z_STREAM_END || z.avail_in != 0 || z.total_out != count ||
        memcmp(back, data, count) != 0)
        fail(name, "zlib does not decode its own stream to the data");
    inflateEnd(&z);

    printf("(** %s.  Bytes of data: %lu.  Bytes of stream: %lu. *)\n", what,
           (unsigned long)count, (unsigned long)used);
    print_list(name, "data", data, count);
    print_list(name, "stream", stream, used);
}

/* Bytes from a fixed generator, so that the vectors are the same on every
 * run.  `spread` is the number of different byte values. */
static void fill(unsigned char *out, size_t count, unsigned seed,
                 unsigned spread) {
    unsigned long x = seed;
    size_t i;
    for (i = 0; i < count; i++) {
        unsigned r;
        x = (x * 1103515245UL + 12345UL) & 0x7fffffffUL;
        r = (unsigned)(x >> 16);
        /* The smaller of two draws, so that some values are common and
         * others rare, and the code lengths differ. */
        if ((r >> 8) % spread < r % spread) r >>= 8;
        out[i] = (unsigned char)(32 + r % spread);
    }
}

int main(void) {
    static unsigned char buf[MAX_DATA];
    const char *hello = "hello, hello, hello, hello";
    const char *text =
        "A compressed data set consists of a series of blocks, corresponding "
        "to successive blocks of input data.  The block sizes are arbitrary, "
        "except that non-compressible blocks are limited to 65,535 bytes.";
    size_t i;

    printf("(** * Deflate: test vectors made by zlib (Layer 1)\n\n"
           "    This file is generated.  Do not edit it.  It is the output "
           "of\n    tests/differential/deflate_vectors.c, built against "
           "zlib %s.\n\n"
           "    Each vector is some data and a raw Deflate stream that "
           "zlib's\n    compressor made from it.  The streams are evidence "
           "of what zlib\n    writes.  They are not part of the definition "
           "of the format. *)\n\n"
           "From Stdlib Require Import ZArith List.\n"
           "Import ListNotations.\n"
           "Local Open Scope Z_scope.\n\n", zlibVersion());

    vector("empty", "No data", buf, 0, 6, Z_DEFAULT_STRATEGY, 0);
    vector("empty_stored", "No data, at level 0", buf, 0, 0,
           Z_DEFAULT_STRATEGY, 0);
    vector("one_byte", "One byte", (const unsigned char *)"a", 1, 6,
           Z_DEFAULT_STRATEGY, 0);
    vector("ten_bytes", "One byte ten times",
           (const unsigned char *)"aaaaaaaaaa", 10, 6, Z_DEFAULT_STRATEGY, 0);
    vector("hello", "A short text with repeats",
           (const unsigned char *)hello, strlen(hello), 9,
           Z_DEFAULT_STRATEGY, 0);
    vector("hello_stored", "The same text at level 0, a stored block",
           (const unsigned char *)hello, strlen(hello), 0,
           Z_DEFAULT_STRATEGY, 0);
    vector("hello_flushed", "The same text in two blocks with an empty "
           "stored block between them",
           (const unsigned char *)hello, strlen(hello), 9,
           Z_DEFAULT_STRATEGY, 7);
    vector("text", "A sentence of RFC 1951",
           (const unsigned char *)text, strlen(text), 9,
           Z_DEFAULT_STRATEGY, 0);
    vector("text_fixed", "The same sentence with the fixed codes",
           (const unsigned char *)text, strlen(text), 9, Z_FIXED, 0);
    vector("text_huffman", "The same sentence with no matches",
           (const unsigned char *)text, strlen(text), 9, Z_HUFFMAN_ONLY, 0);

    memset(buf, 'a', 1000);
    vector("run", "One byte a thousand times, which uses length 258 and "
           "copies that overlap their own output", buf, 1000, 9,
           Z_DEFAULT_STRATEGY, 0);
    vector("run_rle", "The same with matches of distance one only",
           buf, 1000, 9, Z_RLE, 0);

    for (i = 0; i < 256; i++) buf[i] = (unsigned char)i;
    vector("all_bytes", "Every byte value once", buf, 256, 9,
           Z_DEFAULT_STRATEGY, 0);
    for (i = 0; i < 600; i++) buf[i] = (unsigned char)(i % 200);
    vector("far", "A pattern that repeats every 200 bytes, which uses "
           "distances with extra bits", buf, 600, 9, Z_DEFAULT_STRATEGY, 0);

    fill(buf, 2000, 1, 64);
    vector("skewed", "Bytes from a generator, some values common and some "
           "rare", buf, 2000, 9, Z_DEFAULT_STRATEGY, 0);
    fill(buf, 2000, 2, 4);
    vector("four_values", "Bytes from a generator, four values", buf, 2000,
           9, Z_DEFAULT_STRATEGY, 0);
    vector("four_values_flushed", "The same in two blocks", buf, 2000, 9,
           Z_DEFAULT_STRATEGY, 900);
    return 0;
}
