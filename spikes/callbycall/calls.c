/* Run pristine zlib's inflate on cases of calls, with an allocator that
   records what is asked of it and answers as the case says, and print
   each call's answer as driver.ml prints it for the function.

   Standard input, one case to a line, five words: a name; `raw` or
   `zlib`; the window asked for, 8 to 15, or 0 for a zlib stream's own;
   the bytes in hexadecimal (`-` for none); and the calls, with commas
   between.  A call is N:ROOM:FLUSH:ANSWER: the bytes offered, counted
   from the first byte no call has used, and fewer if fewer are left;
   the room; n, s or f for Z_NO_FLUSH, Z_SYNC_FLUSH and Z_FINISH; and g
   or r, for an allocator that grants or refuses what this call asks.
   A call may have a fifth part, K.HH: before the call the caller
   changes a byte that no call has used, the one K places after the
   first such byte, to HH in hexadecimal.  Past the end of the bytes it
   changes nothing.

   For each case one line: the name; for each call
   RET:USED:WROTE:ASKED:TOTAL_IN:TOTAL_OUT:ADLER; all the data written,
   in hexadecimal; and what inflateEnd gave back, in order: W for the
   window and S for the state.  ASKED is the bytes the call asked the
   allocator for, or 0 if it asked for nothing.

   With a file named as the first argument, a line is written there for
   each case too: the name, and for each call DATA_TYPE:MSG, with `-`
   for no message and `_` for each space of one.  The function says
   neither; the test compares them between builds of zlib.

   inflateInit2 asks the allocator once, for the state, and is granted
   it.  Whatever is asked for after that is the window, and a call asks
   at most once.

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
static unsigned long asked_bytes;
static voidpf the_state, the_window;
static char back[8];
static int backs;

static voidpf za(voidpf o, uInt n, uInt s) {
    voidpf p;
    (void)o;
    asks++;
    if (asks > 1) asked_bytes = (unsigned long)n * s;
    if (refuse && asks > 1) return Z_NULL;
    p = malloc((size_t)n * s);
    if (p) {
        live++;
        if (asks == 1) the_state = p; else the_window = p;
    }
    return p;
}

static void zf(voidpf o, voidpf p) {
    (void)o;
    live--;
    if (backs < 6) back[backs++] = p == the_state ? 'S' : p == the_window ? 'W' : '?';
    free(p);
}

static int digit(int c) {
    return c >= '0' && c <= '9' ? c - '0' : c - 'a' + 10;
}

static void die(const char *name, const char *what) {
    fprintf(stderr, "calls: %s: %s\n", name, what);
    exit(1);
}

int main(int argc, char **argv) {
    FILE *side = argc > 1 ? fopen(argv[1], "w") : NULL;
    if (argc > 1 && !side) die(argv[1], "cannot be written");
    while (fgets(line, sizeof line, stdin)) {
        char *name = strtok(line, " \n"), *kind = strtok(NULL, " \n"),
             *bits = strtok(NULL, " \n"), *hex = strtok(NULL, " \n"),
             *calls = strtok(NULL, " \n");
        size_t n = 0, pos = 0, total = 0, i;
        int raw, w;
        z_stream z;
        if (!name) continue;
        if (!kind || !bits || !hex || !calls) die(name, "a case is five words");
        raw = strcmp(kind, "raw") == 0;
        w = atoi(bits);
        if (!(w >= 8 && w <= 15) && !(w == 0 && !raw)) die(name, "the window");
        if (strcmp(hex, "-"))
            for (; hex[2 * n]; n++)
                in[n] = (unsigned char)(digit(hex[2 * n]) * 16
                                        + digit(hex[2 * n + 1]));
        memset(&z, 0, sizeof z);
        asks = 0;
        live = 0;
        refuse = 0;
        backs = 0;
        the_state = the_window = NULL;
        z.zalloc = za;
        z.zfree = zf;
        if (inflateInit2(&z, raw ? -w : w) != Z_OK) die(name, "inflateInit2");
        if (asks != 1) die(name, "inflateInit2 did not ask once");
        printf("%s", name);
        if (side) fprintf(side, "%s", name);
        for (char *c = strtok(calls, ","); c; c = strtok(NULL, ",")) {
            unsigned long offered, room;
            char f, g;
            unsigned long edit_at;
            unsigned edit_to;
            int parts;
            size_t offer, used, wrote;
            unsigned char *piece_block, *put_block, *piece, *put;
            int before = asks, ret, flush;
            parts = sscanf(c, "%lu:%lu:%c:%c:%lu.%2x", &offered, &room, &f, &g,
                           &edit_at, &edit_to);
            if (parts != 4 && parts != 6)
                die(name, "a call that is not N:ROOM:FLUSH:ANSWER or that with :K.HH");
            if (parts == 6 && edit_at < n - pos)
                in[pos + edit_at] = (unsigned char)edit_to;
            flush = f == 'n' ? Z_NO_FLUSH : f == 's' ? Z_SYNC_FLUSH
                    : f == 'f' ? Z_FINISH : -1;
            if (flush < 0) die(name, "a flush value that is not n, s or f");
            if (g != 'g' && g != 'r') die(name, "an answer that is not g or r");
            refuse = g == 'r';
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
            asked_bytes = 0;
            ret = inflate(&z, flush);
            if (asks - before > 1) die(name, "a call asked more than once");
            used = offer - z.avail_in;
            wrote = room - z.avail_out;
            if (z.next_in != piece + used) die(name, "next_in and avail_in disagree");
            if (z.next_out != put + wrote) die(name, "next_out and avail_out disagree");
            memcpy(data + total, put, wrote);
            total += wrote;
            pos += used;
            printf(" %d:%lu:%lu:%lu:%lu:%lu:%08lx", ret, (unsigned long)used,
                   (unsigned long)wrote, asks - before ? asked_bytes : 0UL,
                   z.total_in, z.total_out, z.adler);
            if (side) {
                fprintf(side, " %d:", z.data_type);
                if (!z.msg) fputc('-', side);
                else for (const char *m = z.msg; *m; m++)
                    fputc(*m == ' ' ? '_' : *m, side);
            }
            free(piece_block);
            free(put_block);
            z.next_in = NULL;
            z.next_out = NULL;
        }
        printf(" ");
        if (total == 0) printf("-");
        for (i = 0; i < total; i++) printf("%02x", data[i]);
        refuse = 0;
        if (inflateEnd(&z) != Z_OK) die(name, "inflateEnd");
        if (live != 0) die(name, "inflateEnd left a piece, or gave one back twice");
        back[backs] = 0;
        printf(" %s\n", back);
        if (side) fputc('\n', side);
    }
    if (side && fclose(side)) die("the side file", "cannot be closed");
    return 0;
}
