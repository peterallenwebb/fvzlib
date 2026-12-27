/* Run pristine zlib's inflate call by call on input cut in pieces,
   raw Deflate or, given the argument `zlib`, a zlib stream, and print what each call ends with, in the form driver.ml
   prints.  For the trial, trial.py.

   Standard input: one case to a line, a name, the bytes in hexadecimal
   and the lengths of the pieces with commas between.  A fourth word, if
   there is one, is the room given to each call, with commas between,
   gone round again when it runs out.  Without it there is room for all
   the output.

   With room, the calls are those of a caller that calls again.  A
   piece is given.  While a call fills its room, another call is made
   with what is left of the piece, be it nothing, and new room.  Then
   the next piece is given.  driver.ml makes the same calls.  The loop
   of RoomPieces.v and the caller of spikes/streamobligations are other
   callers: see the README.

   What a call is given is in blocks of memory of exactly its size: the
   input it has not used, copied afresh for each call, and with room the
   output too.  Where that size is nought the call is given the address
   just past a block of one byte.  They are freed when the call returns.
   The Makefile builds zlib itself, and this file, with the address and
   undefined-behaviour checkers.  So zlib cannot read a byte it was not
   given, read input again after its call, or write past its room,
   without the address checker seeing it.

   Standard error: for each input that zlib refuses, the bytes of the
   last block of input it had used and zlib's message.

   Given the argument `used`, a refusing call is printed with the
   bytes it used, as the others are, in place of `?`.  The function of
   Call.v says that number, and the decoders before it do not.

   Given the argument `zlib`, the input is taken as a zlib stream, with
   the 32K window, and not as raw Deflate.  A call that asks for a
   dictionary is printed as `dict`, with the identifier asked for after
   the bytes used and the data so far, and is the last.

   A list of rooms that are all nought is refused: the calls are made
   again while the room is filled, and with no room that has no end. */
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
    int say_used = 0, bits = -15;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "used") == 0) say_used = 1;
        else if (strcmp(argv[i], "zlib") == 0) bits = 15;
        else die("?", "usage: pieces [used] [zlib]");
    }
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
