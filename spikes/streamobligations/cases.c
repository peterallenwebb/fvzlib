/* Runs chosen calls of inflate against pristine zlib and prints each run
 * as Rocq definitions of InflateStream.v: the list of its events, and the
 * life of its stream, from inflateInit2 to inflateEnd.  The Rocq cases are
 * then what zlib did, written out by this program and not by hand.
 *
 * The Makefile writes the output to CaseRuns.v, which is not kept in the
 * repository.  A run that sets the allocator to refuse the window says in
 * its comment whether anything was in fact refused. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "zlib.h"

static int asks, fail_at, frees;
static voidpf the_state;
static char freed[64];
static voidpf za(voidpf o, uInt n, uInt s) { (void)o; asks++; if (asks == fail_at) return Z_NULL; return malloc((size_t)n * s); }
static void zf(voidpf o, voidpf p) {
    (void)o;
    /* which piece is given back: the state, or the other one, the window */
    strcat(freed, frees++ ? "; " : ""); strcat(freed, p == the_state ? "The_state" : "The_window");
    free(p);
}

struct one { int n_in, room, flush; };
struct run {
    const char *name; int wbits; int fail; int len; unsigned char bytes[16];
    int ncalls; struct one calls[12];
};

#define NO Z_NO_FLUSH
#define SYNC Z_SYNC_FLUSH
#define FIN Z_FINISH
static struct run runs[] = {
    {"pending_copy", -15, 0, 4, {0x73, 0xc4, 0x06, 0x00}, 2, {{4, 1, NO}, {0, 63, NO}}},
    {"finish_no_room", -15, 0, 4, {0x73, 0xc4, 0x06, 0x00}, 1, {{4, 1, FIN}}},
    {"raw_all_room", -15, 0, 4, {0x73, 0xc4, 0x06, 0x00}, 1, {{4, 64, NO}}},
    {"raw_all_room_finish", -15, 0, 4, {0x73, 0xc4, 0x06, 0x00}, 1, {{4, 64, FIN}}},
    {"aa_whole", 15, 0, 10, {0x78, 0x9c, 0x4b, 0x4c, 0x04, 0x00, 0x01, 0x25, 0x00, 0xc3}, 1, {{10, 64, NO}}},
    {"aa_no_memory", 15, 2, 10, {0x78, 0x9c, 0x4b, 0x4c, 0x04, 0x00, 0x01, 0x25, 0x00, 0xc3}, 2, {{9, 64, NO}, {1, 64, NO}}},
    {"aa_finish_nine", 15, 2, 10, {0x78, 0x9c, 0x4b, 0x4c, 0x04, 0x00, 0x01, 0x25, 0x00, 0xc3}, 2, {{9, 64, FIN}, {1, 64, FIN}}},
    {"dictionary", 15, 0, 7, {0x78, 0xbb, 0x01, 0x02, 0x03, 0x04, 0x00}, 2, {{7, 64, NO}, {1, 64, NO}}},
    {"bad_check", 15, 0, 10, {0x78, 0x9c, 0x4b, 0x4c, 0x04, 0x00, 0x01, 0x25, 0x00, 0xc4}, 2, {{10, 64, NO}, {0, 64, NO}}},
    {"bad_check_exact", 15, 0, 10, {0x78, 0x9c, 0x4b, 0x4c, 0x04, 0x00, 0x01, 0x25, 0x00, 0xc4}, 1, {{10, 2, NO}}},
    {"bad_check_exact_finish", 15, 0, 10, {0x78, 0x9c, 0x4b, 0x4c, 0x04, 0x00, 0x01, 0x25, 0x00, 0xc4}, 1, {{10, 2, FIN}}},
    {"bad_check_split", 15, 0, 10, {0x78, 0x9c, 0x4b, 0x4c, 0x04, 0x00, 0x01, 0x25, 0x00, 0xc4}, 2, {{6, 2, NO}, {4, 0, NO}}},
    {"raw_sync", -15, 0, 4, {0x73, 0xc4, 0x06, 0x00}, 2, {{4, 1, SYNC}, {0, 63, SYNC}}},
    {"no_header", 15, 0, 3, {0x00, 0x00, 0x4b}, 2, {{1, 1, NO}, {2, 1, NO}}},
    {"dictionary_split", 15, 0, 6, {0x78, 0xbb, 0x01, 0x02, 0x03, 0x04}, 2, {{2, 1, NO}, {4, 1, NO}}},
    {"dictionary_split_finish", 15, 0, 6, {0x78, 0xbb, 0x01, 0x02, 0x03, 0x04}, 3, {{1, 0, FIN}, {0, 0, FIN}, {5, 0, FIN}}},
    {"aa_header_split", 15, 0, 10, {0x78, 0x9c, 0x4b, 0x4c, 0x04, 0x00, 0x01, 0x25, 0x00, 0xc3}, 2, {{1, 64, NO}, {9, 64, NO}}},
    {"header_no_room", 15, 0, 2, {0x78, 0x9c}, 2, {{2, 0, NO}, {0, 0, NO}}},
    {"block_byte_no_room", 15, 0, 3, {0x78, 0x9c, 0x03}, 2, {{3, 0, NO}, {0, 0, NO}}},
    {"aa_cut_check", 15, 0, 9, {0x78, 0x9c, 0x4b, 0x4c, 0x04, 0x00, 0x01, 0x25, 0x00}, 2, {{9, 2, NO}, {0, 0, NO}}},
    {"aa_nine_window", 15, 0, 10, {0x78, 0x9c, 0x4b, 0x4c, 0x04, 0x00, 0x01, 0x25, 0x00, 0xc3}, 2, {{9, 2, NO}, {1, 2, NO}}},
    {"aa_nine_no_window", 15, 0, 10, {0x78, 0x9c, 0x4b, 0x4c, 0x04, 0x00, 0x01, 0x25, 0x00, 0xc3}, 2, {{9, 2, FIN}, {1, 2, NO}}},
    {"aa_no_room", 15, 0, 10, {0x78, 0x9c, 0x4b, 0x4c, 0x04, 0x00, 0x01, 0x25, 0x00, 0xc3}, 2, {{10, 0, NO}, {10, 0, NO}}},
    {"stored_length_no_room", 15, 0, 7, {0x78, 0x9c, 0x01, 0x04, 0x00, 0xfb, 0xff}, 2, {{7, 0, NO}, {0, 0, NO}}},
    {"stored_no_room", 15, 0, 12, {0x78, 0x9c, 0x01, 0x01, 0x00, 0xfe, 0xff, 0x61, 0x00, 0x62, 0x00, 0x62}, 2, {{12, 0, NO}, {12, 0, NO}}},
    {"pending_copy_and_more", -15, 0, 5, {0x73, 0xc4, 0x06, 0x00, 0xff}, 2, {{5, 1, NO}, {5, 63, NO}}},
    /* a header that names a dictionary, and three bytes of its identifier
       that are, as Deflate, a whole block of one byte of data */
    {"identifier_block", 15, 0, 5, {0x78, 0xbb, 0x4b, 0x04, 0x00}, 1, {{5, 64, NO}}},
    /* a plain header and a block of the type the format keeps back, and
       five bytes more: zlib refuses at the third byte */
    {"bad_block_type", 15, 0, 8, {0x78, 0x9c, 0x07, 0x01, 0x02, 0x03, 0x04, 0x05}, 2, {{3, 64, NO}, {5, 64, NO}}},
    /* a raw block with codes of its own, whose first three lengths of the
       code for lengths are 1, 1 and 1: one too many.  They are in the
       first four bytes.  zlib refuses at the tenth, where the lengths end */
    {"codes_refused_late", -15, 0, 10, {0x05, 0xe0, 0x93, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00}, 3,
     {{4, 64, NO}, {5, 64, NO}, {1, 64, NO}}},
    {"aa_bytewise", 15, 0, 10, {0x78, 0x9c, 0x4b, 0x4c, 0x04, 0x00, 0x01, 0x25, 0x00, 0xc3}, 10,
     {{1, 64, NO}, {1, 64, NO}, {1, 64, NO}, {1, 64, NO}, {1, 64, NO}, {1, 64, NO}, {1, 64, NO}, {1, 64, NO}, {1, 64, NO}, {1, 64, NO}}},
};

static void list(const unsigned char *p, int n) {
    int i; printf("[");
    for (i = 0; i < n; i++) printf(i ? "; %d%%Z" : "%d%%Z", p[i]);
    printf("]");
}

int main(void) {
    unsigned r;
    printf("(* Written by cases.c from runs of pristine zlib 1.4.  Not by hand. *)\n");
    printf("From Stdlib Require Import ZArith List.\nRequire Import InflateStream.\nImport ListNotations.\n");
    for (r = 0; r < sizeof runs / sizeof runs[0]; r++) {
        struct run *R = &runs[r]; z_stream z; unsigned char out[64]; int i, pos = 0, e, init_asks;
        int init_ret, refused_any = 0;
        memset(&z, 0, sizeof z); asks = 0; frees = 0; freed[0] = 0; fail_at = R->fail;
        z.zalloc = za; z.zfree = zf;
        init_ret = inflateInit2(&z, R->wbits);
        if (init_ret != Z_OK) { fprintf(stderr, "init failed\n"); return 2; }
        the_state = (voidpf)z.state;
        init_asks = asks;
        printf("\n(* %s: %s stream, %d bytes%s *)\n", R->name, R->wbits < 0 ? "raw" : "zlib", R->len,
               R->fail ? ", the allocator set to refuse the window if it is asked for" : "");
        printf("Definition %s : list event :=\n  [", R->name);
        for (i = 0; i < R->ncalls; i++) {
            struct one *c = &R->calls[i]; int before = asks, ret, used, wrote;
            int n = c->n_in; if (pos + n > R->len) n = R->len - pos;
            z.next_in = R->bytes + pos; z.avail_in = (uInt)n;
            z.next_out = out; z.avail_out = (uInt)c->room;
            ret = inflate(&z, c->flush);
            used = n - (int)z.avail_in; wrote = c->room - (int)z.avail_out;
            if (i) printf(";\n   ");
            printf("({| given := "); list(R->bytes + pos, n);
            if (c->flush != Z_NO_FLUSH && c->flush != Z_SYNC_FLUSH && c->flush != Z_FINISH) { fprintf(stderr, "flush value not covered\n"); return 2; }
            printf("; room := %d; how := %s; granted := %s |},\n    ", c->room,
                   c->flush == Z_FINISH ? "Finish" : c->flush == Z_SYNC_FLUSH ? "Sync_flush" : "No_flush", R->fail ? "false" : "true");
            if (asks > before && R->fail) refused_any = 1;
            if (asks - before > 1) { fprintf(stderr, "more than one request in a call\n"); return 2; }
            printf("{| ret := (%d)%%Z; used := %d; written := ", ret, used); list(out, wrote);
            printf("; asked := %s;\n       total_in := %lu; total_out := %lu; adler := %lu%%Z |})",
                   asks > before ? "true" : "false", z.total_in, z.total_out, z.adler);
            pos += used;
        }
        printf("].\n");
        e = inflateEnd(&z);
        printf("(* inflateInit2 asked %d; the calls of inflate asked %d%s; inflateEnd returned %d and freed %d *)\n",
               init_asks, asks - init_asks, R->fail && !refused_any ? ", so nothing was refused" : "", e, frees);
        printf("Definition %s_life : life :=\n  {| state_granted := true; init_ret := (%d)%%Z; calls := %s;\n     ended := Some ((%d)%%Z, [%s]) |}.\n",
               R->name, init_ret, R->name, e, freed);
    }
    {
        /* the stream not set up: the request of inflateInit2 refused */
        z_stream z; int init_ret;
        memset(&z, 0, sizeof z); asks = 0; frees = 0; freed[0] = 0; fail_at = 1;
        z.zalloc = za; z.zfree = zf;
        init_ret = inflateInit2(&z, 15);
        if (z.state != Z_NULL || frees != 0 || asks != 1) { fprintf(stderr, "unexpected after a refused inflateInit2\n"); return 2; }
        printf("\n(* no_state: the request of inflateInit2 refused; it asked %d and freed %d *)\n", asks, frees);
        printf("Definition no_state_life : life :=\n  {| state_granted := false; init_ret := (%d)%%Z; calls := []; ended := None |}.\n", init_ret);
    }
    return 0;
}
