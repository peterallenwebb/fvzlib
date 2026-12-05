/* Give Deflate inputs to zlib's inflate() and to puff, and print what each
 * answers.
 *
 * The inputs come on standard input, one to a line: a name, and the bytes
 * in hexadecimal, or `-` for no bytes.  tools/deflate_differential.py
 * writes them, from tests/differential/deflate_cases.txt and from the
 * streams of spec/format/DeflateVectors.v.
 *
 * For each input the program prints the name and three answers:
 *
 *   whole    zlib's inflate(), given all the input and all the room for
 *            output in one call, with Z_FINISH;
 *   pieces   zlib's inflate(), given the input one byte at a time and room
 *            for the output one byte at a time, with Z_NO_FLUSH;
 *   puff     puff(), from contrib/puff of the same zlib tree.
 *
 * An answer is one of
 *
 *   decoded:USED:DATA   the data in hexadecimal, `-` for none, and the
 *                       number of bytes of input used
 *   invalid:WHY         zlib's message with `_` for each space, or the
 *                       number puff returned
 *   incomplete          the input ended, and nothing wrong was found
 *   huge                more output than this program has room for.  The
 *                       fixed set has no such input, and the test fails
 *                       if it meets one.
 *
 * The input is raw Deflate, with no zlib or gzip wrapper.  Each input is
 * in a block of memory of exactly its length, so that the address checker
 * sees a read past its end.
 *
 * With the argument `cut`, the program gives the input to zlib's inflate()
 * in pieces of given sizes, with room for the output in pieces of given
 * sizes, and Z_NO_FLUSH.  Each line of standard input is a name, the sizes
 * of the pieces of input, the sizes of the pieces of room, and the bytes.
 * Sizes are written as `5,300,1`.  They are used in turn, and after the
 * last the first is used again.  The program prints the name and one
 * answer.  Each piece of input and each piece of room is a block of memory
 * of exactly its size, so the address checker sees a read past the end of
 * a piece of input and a write past the end of a piece of room.
 *
 * Anything else that happens is a failure of the test, and the program
 * says what on standard error and stops.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "zlib.h"
#include "puff.h"

/* The most output any input may give. */
#define ROOM (1UL << 20)

static void fail(const char *name, const char *what) {
    fprintf(stderr, "deflate_cases: %s: %s\n", name, what);
    exit(1);
}

static void decoded(unsigned long used, const unsigned char *data,
                    unsigned long count) {
    unsigned long i;
    printf(" decoded:%lu:", used);
    if (count == 0) printf("-");
    for (i = 0; i < count; i++) printf("%02x", data[i]);
}

static void invalid(const char *why) {
    printf(" invalid:");
    for (; *why != 0; why++) putchar(*why == ' ' ? '_' : *why);
}

static void start(const char *name, z_stream *z) {
    memset(z, 0, sizeof *z);
    if (inflateInit2(z, -15) != Z_OK) fail(name, "inflateInit2");
}

static void whole(const char *name, const unsigned char *in, size_t count,
                  unsigned char *out) {
    z_stream z;
    int ret;

    start(name, &z);
    z.next_in = (unsigned char *)in;
    z.avail_in = (uInt)count;
    z.next_out = out;
    z.avail_out = (uInt)ROOM;
    ret = inflate(&z, Z_FINISH);
    if (ret == Z_STREAM_END)
        decoded(z.total_in, out, z.total_out);
    else if (ret == Z_DATA_ERROR)
        invalid(z.msg != Z_NULL ? z.msg : "(no message)");
    else if (ret == Z_BUF_ERROR && z.avail_out != 0)
        printf(" incomplete");
    else if (ret == Z_BUF_ERROR)
        printf(" huge");
    else
        fail(name, "inflate with Z_FINISH returned what it should not");
    if (inflateEnd(&z) != Z_OK) fail(name, "inflateEnd");
}

static void pieces(const char *name, const unsigned char *in, size_t count,
                   unsigned char *out) {
    z_stream z;
    size_t fed = 0, room = 0, calls = 0;
    int ret;

    start(name, &z);
    z.next_in = (unsigned char *)in;
    z.next_out = out;
    for (;;) {
        if (z.avail_in == 0 && fed < count) { z.avail_in = 1; fed++; }
        if (z.avail_out == 0 && room < ROOM) { z.avail_out = 1; room++; }
        if (++calls > 4 * (count + ROOM) + 16)
            fail(name, "inflate a byte at a time does not come to an end");
        ret = inflate(&z, Z_NO_FLUSH);
        if (ret == Z_STREAM_END) {
            decoded(z.total_in, out, z.total_out);
            break;
        }
        if (ret == Z_DATA_ERROR) {
            invalid(z.msg != Z_NULL ? z.msg : "(no message)");
            break;
        }
        if (ret == Z_BUF_ERROR) {
            /* No progress was possible. */
            if (z.avail_out == 0) {
                if (room < ROOM) continue;  /* a byte of room next time */
                printf(" huge");
                break;
            }
            if (z.avail_in != 0 || fed < count)
                fail(name, "inflate made no progress with input and room");
            printf(" incomplete");
            break;
        }
        if (ret != Z_OK)
            fail(name, "inflate with Z_NO_FLUSH returned what it should not");
    }
    if (inflateEnd(&z) != Z_OK) fail(name, "inflateEnd");
}

/* Sizes such as `5,300,1`: used in turn, and then again from the first. */
struct sizes {
    size_t *of;
    size_t count, next;
};

static void read_sizes(const char *name, const char *text, struct sizes *s) {
    const char *at;
    char *end;

    s->count = 1;
    s->next = 0;
    for (at = text; *at != 0; at++) s->count += *at == ',';
    s->of = malloc(s->count * sizeof *s->of);
    if (s->of == NULL) fail(name, "no memory");
    s->count = 0;
    for (at = text;; at = end + 1) {
        unsigned long size = strtoul(at, &end, 10);
        if (end == at || size == 0 || size > ROOM || (*end != 0 && *end != ','))
            fail(name, "sizes are numbers from 1, with commas between");
        s->of[s->count++] = size;
        if (*end == 0) break;
    }
}

static size_t next_size(struct sizes *s) {
    size_t size = s->of[s->next];
    s->next = (s->next + 1) % s->count;
    return size;
}

static void cut(const char *name, const unsigned char *in, size_t count,
                unsigned char *out, struct sizes *ins, struct sizes *outs) {
    z_stream z;
    unsigned char *piece = NULL;    /* the piece of input now given */
    unsigned char *space = NULL;    /* the piece of room now given */
    size_t fed = 0, room = 0, given = 0, calls = 0, size;
    int ret;

    start(name, &z);
    for (;;) {
        if (z.avail_in == 0 && fed < count) {
            size = next_size(ins);
            if (size > count - fed) size = count - fed;
            free(piece);
            piece = malloc(size);       /* exactly the piece, and no more */
            if (piece == NULL) fail(name, "no memory");
            memcpy(piece, in + fed, size);
            z.next_in = piece;
            z.avail_in = (uInt)size;
            fed += size;
        }
        if (z.avail_out == 0 && room < ROOM) {
            if (space != NULL) memcpy(out + room - given, space, given);
            size = next_size(outs);
            if (size > ROOM - room) size = ROOM - room;
            free(space);
            space = malloc(size);       /* exactly the room, and no more */
            if (space == NULL) fail(name, "no memory");
            z.next_out = space;
            z.avail_out = (uInt)size;
            given = size;
            room += size;
        }
        if (++calls > 4 * (count + ROOM) + 16)
            fail(name, "inflate in pieces does not come to an end");
        ret = inflate(&z, Z_NO_FLUSH);
        if (ret == Z_STREAM_END) {
            if (z.total_out != room - z.avail_out)
                fail(name, "total_out is not the output there is");
            if (space != NULL)
                memcpy(out + room - given, space, given - z.avail_out);
            decoded(z.total_in, out, z.total_out);
            break;
        }
        if (ret == Z_DATA_ERROR) {
            invalid(z.msg != Z_NULL ? z.msg : "(no message)");
            break;
        }
        if (ret == Z_BUF_ERROR) {
            /* No progress was possible. */
            if (z.avail_out == 0) {
                if (room < ROOM) continue;  /* more room next time */
                printf(" huge");
                break;
            }
            if (z.avail_in != 0 || fed < count)
                fail(name, "inflate made no progress with input and room");
            printf(" incomplete");
            break;
        }
        if (ret != Z_OK)
            fail(name, "inflate with Z_NO_FLUSH returned what it should not");
    }
    if (inflateEnd(&z) != Z_OK) fail(name, "inflateEnd");
    free(piece);
    free(space);
}

static void by_puff(const char *name, const unsigned char *in, size_t count,
                    unsigned char *out) {
    unsigned long room = ROOM, used = count;
    char why[32];
    int ret;

    ret = puff(out, &room, in, &used);
    if (ret == 0)
        decoded(used, out, room);
    else if (ret == 2)
        printf(" incomplete");
    else if (ret == 1)
        printf(" huge");
    else if (ret < 0) {
        sprintf(why, "%d", ret);
        invalid(why);
    } else
        fail(name, "puff returned what it should not");
}

static int digit(const char *name, int c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    fail(name, "not a hexadecimal digit");
    return 0;
}

int main(int argc, char **argv) {
    int cutting = argc == 2 && strcmp(argv[1], "cut") == 0;
    unsigned char *out = malloc(ROOM);
    char *line = NULL;
    size_t size = 0;

    if (argc != 1 && !cutting) fail("(start)", "the argument is `cut`");
    if (out == NULL) fail("(start)", "no memory");
    while (getline(&line, &size, stdin) != -1) {
        char *name = strtok(line, " \n"), *in_sizes = NULL, *out_sizes = NULL;
        char *hex;
        unsigned char *in;
        size_t count, i;

        if (name == NULL) continue;
        if (cutting) {
            in_sizes = strtok(NULL, " \n");
            out_sizes = strtok(NULL, " \n");
            if (in_sizes == NULL || out_sizes == NULL)
                fail(name, "no sizes");
        }
        hex = strtok(NULL, " \n");
        if (hex == NULL) fail(name, "no bytes");
        if (strcmp(hex, "-") == 0) hex = "";
        if (strlen(hex) % 2 != 0) fail(name, "half a byte");
        count = strlen(hex) / 2;
        in = malloc(count);         /* exactly the input, and no more */
        if (in == NULL && count != 0) fail(name, "no memory");
        for (i = 0; i < count; i++)
            in[i] = (unsigned char)(digit(name, hex[2 * i]) * 16 +
                                    digit(name, hex[2 * i + 1]));
        printf("%s", name);
        if (cutting) {
            struct sizes ins, outs;
            read_sizes(name, in_sizes, &ins);
            read_sizes(name, out_sizes, &outs);
            cut(name, in, count, out, &ins, &outs);
            free(ins.of);
            free(outs.of);
        } else {
            whole(name, in, count, out);
            pieces(name, in, count, out);
            by_puff(name, in, count, out);
        }
        printf("\n");
        free(in);
    }
    free(line);
    free(out);
    return 0;
}
