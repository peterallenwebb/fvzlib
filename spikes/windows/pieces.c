/* Run pristine zlib's inflate call by call, with a window asked for,
   and print what each call ends with, in the form driver.ml prints.
   It is pieces.c of spikes/shortread, with the window as an argument:
   `raw N`, raw Deflate with a window of 2^N bytes; or `zlib N`, a zlib
   stream with the window asked for, N nought or from 8 to 15.  A call
   that refuses is printed with the bytes it used.  See that file for
   the calls made and for how the memory given to a call is laid out. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "zlib.h"

#define ROOM (1 << 22)
#define ROOMS 64
static unsigned char in[1 << 20], out[ROOM];
static char line[1 << 22];

static int digit(int c) {
    return c >= '0' && c <= '9' ? c - '0' : c - 'a' + 10;
}

static void die(const char *name, const char *what) {
    fprintf(stderr, "pieces: %s: %s\n", name, what);
    exit(1);
}

int main(int argc, char **argv) {
    int say_used = 1, bits = 0;
    if (argc == 3 && strcmp(argv[1], "raw") == 0) bits = -atoi(argv[2]);
    else if (argc == 3 && strcmp(argv[1], "zlib") == 0) bits = atoi(argv[2]);
    else die("?", "usage: pieces raw N | zlib N");
    while (fgets(line, sizeof line, stdin)) {
        char *name = strtok(line, " \n"), *hex = strtok(NULL, " \n"),
             *cuts = strtok(NULL, " \n"), *rooms = strtok(NULL, " \n");
        size_t n = 0, at = 0, room[ROOMS], nrooms = 0, turn = 0;
        unsigned long total = 0;
        z_stream z;
        int ret = Z_OK;
        if (!name || !hex || !cuts) die("?", "not a name, bytes and cuts");
        if (strcmp(hex, "-"))
            for (; hex[2 * n]; n++)
                in[n] = (unsigned char)(digit(hex[2 * n]) * 16
                                        + digit(hex[2 * n + 1]));
        if (rooms) {
            char *r = rooms;
            while (*r && nrooms < ROOMS) {
                room[nrooms++] = (size_t)strtoul(r, &r, 10);
                if (*r == ',') r++;
            }
            if (*r || nrooms == 0) die(name, "too many rooms, or none");
            {
                size_t most = 0, i;
                for (i = 0; i < nrooms; i++)
                    if (room[i] > most) most = room[i];
                if (most == 0) die(name, "no room at any call");
            }
        }
        memset(&z, 0, sizeof z);
        if (inflateInit2(&z, bits) != Z_OK) die(name, "inflateInit2");
        printf("%s", name);
        for (char *c = strtok(cuts, ","); c && ret == Z_OK;
             c = strtok(NULL, ",")) {
            size_t left = (size_t)atol(c);      /* of this piece */
            int again;
            if (at + left > n) die(name, "pieces longer than the input");
            do {
                size_t space = rooms ? room[turn++ % nrooms] : ROOM - total;
                unsigned char *piece_block = malloc(left ? left : 1);
                unsigned char *put_block = rooms ? malloc(space ? space : 1)
                                                 : NULL;
                unsigned char *piece, *put;
                size_t used, wrote;
                if (!piece_block || (rooms && !put_block))
                    die(name, "no memory");
                piece = left ? piece_block : piece_block + 1;
                put = !rooms ? out + total
                      : space ? put_block : put_block + 1;
                if (space > ROOM - total) die(name, "no room");
                memcpy(piece, in + at, left);
                z.next_in = piece;
                z.avail_in = (unsigned)left;
                z.next_out = put;
                z.avail_out = (unsigned)space;
                ret = inflate(&z, Z_NO_FLUSH);
                used = left - z.avail_in;
                wrote = space - z.avail_out;
                if (rooms) {
                    memcpy(out + total, put, wrote);
                    free(put_block);
                }
                total += wrote;
                if (total != z.total_out) die(name, "total_out is wrong");
                if (ret == Z_DATA_ERROR) {
                    if (say_used)
                        printf(" bad:%lu:%lu", (unsigned long)used, total);
                    else
                        printf(" bad:?:%lu", total);
                    fprintf(stderr, "%s used %lu of %lu: %s\n", name,
                            (unsigned long)used, (unsigned long)left,
                            z.msg ? z.msg : "");
                } else if (ret == Z_NEED_DICT) {
                    printf(" dict:%lu:%lu:%08lx", (unsigned long)used, total,
                           (unsigned long)z.adler);
                } else {
                    printf(" %s:%lu:%lu",
                           ret == Z_OK ? "ok" : ret == Z_STREAM_END ? "end"
                           : ret == Z_BUF_ERROR ? "buf" : "other",
                           (unsigned long)used, total);
                }
                free(piece_block);
                z.next_in = NULL;
                z.next_out = NULL;
                at += used;
                left -= used;
                /* Z_BUF_ERROR says that nothing could be done.  It is
                   not final: the caller gives more input. */
                again = rooms && wrote == space
                        && (ret == Z_OK || ret == Z_BUF_ERROR);
                if (ret == Z_BUF_ERROR) ret = Z_OK;
            } while (again);
            if (!rooms && ret == Z_OK && left != 0)
                die(name, "input left with room to spare");
            if (rooms && ret == Z_OK && left != 0)
                die(name, "input left though the room was not filled");
        }
        if (!rooms && total == ROOM) die(name, "no room");
        printf(" ");
        if (total == 0) printf("-");
        for (unsigned long i = 0; i < total; i++) printf("%02x", out[i]);
        printf("\n");
        inflateEnd(&z);
    }
    return 0;
}
