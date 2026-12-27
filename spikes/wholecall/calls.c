/* Run pristine zlib's inflate on cases of calls, with an allocator that
   counts what is asked of it and can refuse the window, and print each
   call's answer as driver.ml prints it for the function.

   Standard input, one case to a line, five words: a name; `raw` or
   `zlib`; the bytes in hexadecimal (`-` for none); 1 if the allocator
   refuses the window and 0 if it grants it; and the calls, with commas
   between.  A call is N:ROOM:FLUSH: the bytes offered, counted from the
   first byte no call has used, and fewer if fewer are left; the room;
   and n, s or f for Z_NO_FLUSH, Z_SYNC_FLUSH and Z_FINISH.

   For each case one line: the name; for each call
   RET:USED:WROTE:ASKED:TOTAL_IN:TOTAL_OUT:ADLER; and all the data
   written, in hexadecimal.

   inflateInit2 asks the allocator once, for the state, and is granted
   it.  Whatever is asked for after that is the window.  ASKED is how
   many times the call asked.

   What a call is given is in blocks of memory of exactly its size: the
   input offered, copied afresh for each call, and the room.  Where that
   size is nought the call is given the address just past a block of one
   byte.  They are freed when the call returns.  The Makefile builds
   zlib itself, and this file, with the address and undefined-behaviour
   checkers.

   After the calls inflateEnd is called, and must return Z_OK and give
   back all that was granted, each piece once. */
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
    fprintf(stderr, "calls: %s: %s\n", name, what);
    exit(1);
}

int main(void) {
    while (fgets(line, sizeof line, stdin)) {
        char *name = strtok(line, " \n"), *kind = strtok(NULL, " \n"),
             *hex = strtok(NULL, " \n"), *ref = strtok(NULL, " \n"),
             *calls = strtok(NULL, " \n");
        size_t n = 0, pos = 0, total = 0, i;
        z_stream z;
        if (!name) continue;
        if (!kind || !hex || !ref || !calls) die(name, "a case is five words");
        if (strcmp(hex, "-"))
            for (; hex[2 * n]; n++)
                in[n] = (unsigned char)(digit(hex[2 * n]) * 16
                                        + digit(hex[2 * n + 1]));
        memset(&z, 0, sizeof z);
        asks = 0;
        live = 0;
        refuse = strcmp(ref, "1") == 0;
        z.zalloc = za;
        z.zfree = zf;
        if (inflateInit2(&z, strcmp(kind, "raw") == 0 ? -15 : 15) != Z_OK)
            die(name, "inflateInit2");
        if (asks != 1) die(name, "inflateInit2 did not ask once");
        printf("%s", name);
        for (char *c = strtok(calls, ","); c; c = strtok(NULL, ",")) {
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
            printf(" %d:%lu:%lu:%d:%lu:%lu:%08lx", ret, (unsigned long)used,
                   (unsigned long)wrote, asks - before, z.total_in,
                   z.total_out, z.adler);
            free(piece_block);
            free(put_block);
            z.next_in = NULL;
            z.next_out = NULL;
        }
        printf(" ");
        if (total == 0) printf("-");
        for (i = 0; i < total; i++) printf("%02x", data[i]);
        printf("\n");
        if (inflateEnd(&z) != Z_OK) die(name, "inflateEnd");
        if (live != 0) die(name, "inflateEnd left a piece, or gave one back twice");
    }
    return 0;
}
