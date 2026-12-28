/* Bring pristine zlib's inflate to a place by some calls, then give it
   more calls, and print every answer.  For place.py, which tries the
   design's hypothesis that the place decides what follows.

   The window is 32K, no dictionary is set, and the allocator grants
   whatever is asked.  The format of a case is before main, below.

   What a call is given is in blocks of memory of exactly its size, as
   in calls.c, and the Makefile builds zlib itself, and this file, with
   the address and undefined-behaviour checkers. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "zlib.h"

static unsigned char in[1 << 20], data[1 << 22];
static char line[1 << 22];
static int asks, refuse, live;

static voidpf za(voidpf o, uInt n, uInt s) {
    voidpf p;
    (void)o;
    asks++;
    if (refuse && asks > 1) return Z_NULL;
    p = malloc((size_t)n * s);
    if (p) live++;
    return p;
}

static void zf(voidpf o, voidpf p) {
    (void)o;
    live--;
    free(p);
}

static int digit(int c) {
    return c >= '0' && c <= '9' ? c - '0' : c - 'a' + 10;
}

static void die(const char *name, const char *what) {
    fprintf(stderr, "place: %s: %s\n", name, what);
    exit(1);
}


/* One call.  With `capped`, the offer and the room are cut so that the
   bytes used in all do not pass cap_in and the bytes written in all do
   not pass cap_out. */
static z_stream z;
static size_t n, pos, total;
static int last;

static void call(const char *name, const char *c, int capped,
                 size_t cap_in, size_t cap_out) {
    unsigned long offered, room;
    char f;
    size_t offer, used, wrote;
    unsigned char *piece_block, *put_block, *piece, *put;
    int before = asks, ret, flush;
    if (sscanf(c, "%lu:%lu:%c", &offered, &room, &f) != 3)
        die(name, "a call that is not N:ROOM:FLUSH");
    flush = f == 'n' ? Z_NO_FLUSH : f == 's' ? Z_SYNC_FLUSH
            : f == 'f' ? Z_FINISH : -1;
    if (flush < 0) die(name, "a flush value that is not n, s or f");
    offer = offered < n - pos ? offered : n - pos;
    if (capped) {
        if (pos > cap_in || total > cap_out) die(name, "past a cap");
        if (offer > cap_in - pos) offer = cap_in - pos;
        if (room > cap_out - total) room = cap_out - total;
    }
    if (room > sizeof data - total) die(name, "no room");
    piece_block = malloc(offer ? offer : 1);
    put_block = malloc(room ? room : 1);
    if (!piece_block || !put_block) die(name, "no memory");
    piece = offer ? piece_block : piece_block + 1;
    put = room ? put_block : put_block + 1;
    memcpy(piece, in + pos, offer);
    z.next_in = piece;
    z.avail_in = (unsigned)offer;
    z.next_out = put;
    z.avail_out = (unsigned)room;
    ret = inflate(&z, flush);
    used = offer - z.avail_in;
    wrote = room - z.avail_out;
    if (z.next_in != piece + used) die(name, "next_in and avail_in disagree");
    if (z.next_out != put + wrote) die(name, "next_out and avail_out disagree");
    memcpy(data + total, put, wrote);
    total += wrote;
    pos += used;
    last = ret;
    printf(" %d:%lu:%lu:%d:%lu:%lu:%08lx:%d", ret, (unsigned long)used,
           (unsigned long)wrote, asks - before, z.total_in,
           z.total_out, z.adler, z.data_type);
    free(piece_block);
    free(put_block);
    z.next_in = NULL;
    z.next_out = NULL;
}

/* Standard input, one case to a line, seven words: a name; `raw` or
   `zlib`; the bytes in hexadecimal; the cap on the bytes used and the
   cap on the bytes written, for the first calls; the first calls; and
   the calls after them, which are not capped (`-` for none).

   For each case one line: the name; the first calls' answers; `@`, the
   bytes used and written by them, the last return value and data_type;
   the later calls' answers; and the data the later calls wrote. */
int main(void) {
    while (fgets(line, sizeof line, stdin)) {
        char *name = strtok(line, " \n"), *kind = strtok(NULL, " \n"),
             *hex = strtok(NULL, " \n"), *ci = strtok(NULL, " \n"),
             *co = strtok(NULL, " \n"), *first = strtok(NULL, " \n"),
             *after = strtok(NULL, " \n");
        size_t i, cap_in, cap_out, place;
        char *save;
        if (!name) continue;
        if (!kind || !hex || !ci || !co || !first || !after)
            die(name, "a case is seven words");
        n = 0; pos = 0; total = 0; last = 99;
        if (strcmp(hex, "-"))
            for (; hex[2 * n]; n++)
                in[n] = (unsigned char)(digit(hex[2 * n]) * 16
                                        + digit(hex[2 * n + 1]));
        cap_in = strtoul(ci, NULL, 10);
        cap_out = strtoul(co, NULL, 10);
        memset(&z, 0, sizeof z);
        asks = 0; live = 0; refuse = 0;
        z.zalloc = za;
        z.zfree = zf;
        if (inflateInit2(&z, strcmp(kind, "raw") == 0 ? -15 : 15) != Z_OK)
            die(name, "inflateInit2");
        printf("%s", name);
        for (char *c = strtok_r(first, ",", &save); c; c = strtok_r(NULL, ",", &save))
            call(name, c, 1, cap_in, cap_out);
        printf(" @ %lu %lu %d %d |", (unsigned long)pos, (unsigned long)total,
               last, z.data_type);
        place = total;
        if (strcmp(after, "-"))
            for (char *c = strtok_r(after, ",", &save); c; c = strtok_r(NULL, ",", &save))
                call(name, c, 0, 0, 0);
        printf(" ");
        if (total == place) printf("-");
        for (i = place; i < total; i++) printf("%02x", data[i]);
        printf("\n");
        if (inflateEnd(&z) != Z_OK) die(name, "inflateEnd");
        if (live != 0) die(name, "inflateEnd left a piece, or gave one back twice");
    }
    return 0;
}
