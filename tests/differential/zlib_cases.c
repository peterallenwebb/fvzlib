/* Give zlib streams to zlib, and print what it answers.
 *
 * With no argument, the inputs come on standard input, one to a line: a
 * name, and the bytes in hexadecimal, or `-` for no bytes.
 * tools/zlib_differential.py writes them.
 *
 * For each input the program prints the name and three answers:
 *
 *   whole       inflate(), after inflateInit(), given all the input and
 *               all the room for output in one call, with Z_FINISH;
 *   pieces      inflate(), after inflateInit(), given the input one byte
 *               at a time and room for the output one byte at a time, with
 *               Z_NO_FLUSH;
 *   uncompress  uncompress2() and uncompress().
 *
 * An answer of inflate() is one of
 *
 *   decoded:USED:DATA   the data in hexadecimal, `-` for none, and the
 *                       number of bytes of input used
 *   invalid:WHY         zlib's message with `_` for each space
 *   incomplete          the input ended, and nothing wrong was found
 *   dictionary:ID       inflate() returned Z_NEED_DICT, and ID is the
 *                       identifier it left in the stream's adler field
 *   huge                more output than this program has room for.  The
 *                       fixed set has no such input, and the test fails
 *                       if it meets one.
 *
 * The answer for uncompress is one of
 *
 *   decoded:USED:DATA   uncompress2() returned Z_OK, with USED in
 *                       *sourceLen
 *   returns:CODE        it returned CODE, which is not Z_OK
 *
 * uncompress2() is given more room than any input needs.  uncompress() is
 * then called.  If uncompress2() decoded, uncompress() is given a block of
 * memory of exactly the length of the data, and must return Z_OK and the
 * same data.  If it did not, uncompress() must return the same code.  The
 * program fails if it does not, so one answer is printed for the two.
 *
 * inflateInit() asks for a zlib stream and a window of 32K, as
 * uncompress() does.  Each input is in a block of memory of exactly its
 * length, so that the address checker sees a read past its end.
 *
 * With the argument `make`, the program makes zlib streams.  Each line of
 * standard input is a name, a number, and data in hexadecimal.  The last
 * digit of the number is the compression level, 0 to 9, and what is
 * before it is the strategy: 0 for Z_DEFAULT_STRATEGY, which may be left
 * out, 1 for Z_FILTERED, 2 for Z_HUFFMAN_ONLY, 3 for Z_RLE and 4 for
 * Z_FIXED.  With the default strategy the program calls compress2().
 * With another it calls deflateInit2(), with the window and the memory
 * level that compress2() uses, and deflate() once with Z_FINISH.  It
 * prints the name and the stream, after uncompress() has given the data
 * back from it.
 *
 * With the argument `room`, the program calls uncompress2() and
 * uncompress() with a given amount of room.  Each line of standard input
 * is a name, the room in bytes, and the source in hexadecimal.  The
 * destination is a block of memory of exactly that many bytes.  The
 * program prints the name, the value uncompress2() returned, *destLen and
 * *sourceLen on return, and bytes of the destination: all of it if the
 * value is Z_BUF_ERROR, and its first *destLen bytes otherwise.
 * uncompress() must return the same value and leave the same in *destLen
 * and in every byte of the destination, or the program fails.
 *
 * With the argument `cut`, the program gives the input to inflate(), after
 * inflateInit(), in pieces of given sizes, with room for the output in
 * pieces of given sizes, and Z_NO_FLUSH.  Each line of standard input is a
 * name, the sizes of the pieces of input, the sizes of the pieces of room,
 * and the bytes.  Sizes are written as `5,300,1`.  They are used in turn,
 * and after the last the first is used again.  The program prints the name
 * and one answer of inflate().  Each piece of input and each piece of room
 * is a block of memory of exactly its size, so the address checker sees a
 * read past the end of a piece of input and a write past the end of a
 * piece of room.
 *
 * Anything else that happens is a failure of the test, and the program
 * says what on standard error and stops.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "zlib.h"

/* The most output any input may give. */
#define ROOM (1UL << 20)

static void fail(const char *name, const char *what) {
    fprintf(stderr, "zlib_cases: %s: %s\n", name, what);
    exit(1);
}

static void print_hex(const unsigned char *data, unsigned long count) {
    unsigned long i;
    if (count == 0) printf("-");
    for (i = 0; i < count; i++) printf("%02x", data[i]);
}

static void decoded(unsigned long used, const unsigned char *data,
                    unsigned long count) {
    printf(" decoded:%lu:", used);
    print_hex(data, count);
}

static void invalid(const char *why) {
    printf(" invalid:");
    for (; *why != 0; why++) putchar(*why == ' ' ? '_' : *why);
}

static void start(const char *name, z_stream *z) {
    memset(z, 0, sizeof *z);
    if (inflateInit(z) != Z_OK) fail(name, "inflateInit");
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
    else if (ret == Z_NEED_DICT)
        printf(" dictionary:%lu", z.adler);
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
        if (ret == Z_NEED_DICT) {
            printf(" dictionary:%lu", z.adler);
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
        if (ret == Z_NEED_DICT) {
            printf(" dictionary:%lu", z.adler);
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

static void by_uncompress(const char *name, const unsigned char *in,
                          size_t count, unsigned char *out) {
    uLongf got = ROOM, again;
    uLong used = count;
    unsigned char *exact;
    int ret, second;

    ret = uncompress2(out, &got, in, &used);
    if (ret == Z_OK) {
        decoded(used, out, got);
        exact = malloc(got);        /* exactly the data, and no more */
        if (exact == NULL && got != 0) fail(name, "no memory");
        again = got;
        second = uncompress(exact, &again, in, count);
        if (second != Z_OK)
            fail(name, "uncompress2 decodes, and uncompress, with room for "
                       "exactly the data, does not");
        if (again != got || (got != 0 && memcmp(exact, out, got) != 0))
            fail(name, "uncompress and uncompress2 give different data");
        free(exact);
    } else {
        printf(" returns:%d", ret);
        again = ROOM;
        second = uncompress(out, &again, in, count);
        if (second != ret)
            fail(name, "uncompress and uncompress2 return different codes");
    }
}

static int digit(const char *name, int c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    fail(name, "not a hexadecimal digit");
    return 0;
}

/* The bytes that `hex` writes out, in a block of exactly their length. */
static unsigned char *bytes_of(const char *name, const char *hex,
                               size_t *count) {
    unsigned char *bytes;
    size_t i;

    if (strcmp(hex, "-") == 0) hex = "";
    if (strlen(hex) % 2 != 0) fail(name, "half a byte");
    *count = strlen(hex) / 2;
    bytes = malloc(*count);
    if (bytes == NULL && *count != 0) fail(name, "no memory");
    for (i = 0; i < *count; i++)
        bytes[i] = (unsigned char)(digit(name, hex[2 * i]) * 16 +
                                   digit(name, hex[2 * i + 1]));
    return bytes;
}

/* One line of `make`: compress the data, and require it back. */
static void make(const char *name, int level, int strategy,
                 const unsigned char *data, size_t count) {
    uLongf made = compressBound(count), got = count;
    unsigned char *stream = malloc(made), *back = malloc(count);

    if (stream == NULL || (back == NULL && count != 0))
        fail(name, "no memory");
    if (made > ROOM) fail(name, "too much data");
    if (strategy == Z_DEFAULT_STRATEGY) {
        if (compress2(stream, &made, data, count, level) != Z_OK)
            fail(name, "compress2");
    } else {
        z_stream z;

        memset(&z, 0, sizeof z);
        if (deflateInit2(&z, level, Z_DEFLATED, MAX_WBITS, 8, strategy)
                != Z_OK)
            fail(name, "deflateInit2");
        z.next_in = (Bytef *)data;
        z.avail_in = (uInt)count;
        z.next_out = stream;
        z.avail_out = (uInt)made;
        if (deflate(&z, Z_FINISH) != Z_STREAM_END)
            fail(name, "deflate did not finish");
        made = z.total_out;
        if (deflateEnd(&z) != Z_OK) fail(name, "deflateEnd");
    }
    if (uncompress(back, &got, stream, made) != Z_OK || got != count ||
        (count != 0 && memcmp(back, data, count) != 0))
        fail(name, "uncompress does not give the data back");
    printf("%s ", name);
    print_hex(stream, made);
    printf("\n");
    free(stream);
    free(back);
}

/* One line of `room`: uncompress2() and uncompress() with this much room. */
static void with_room(const char *name, size_t room, const unsigned char *in,
                      size_t count) {
    unsigned char *dest = malloc(room), *again = malloc(room);
    uLongf got = room, got_again = room;
    uLong used = count;
    int ret, second;

    if ((dest == NULL || again == NULL) && room != 0) fail(name, "no memory");
    if (room != 0) {
        memset(dest, 0xa5, room);
        memset(again, 0xa5, room);
    }
    ret = uncompress2(dest, &got, in, &used);
    second = uncompress(again, &got_again, in, count);
    if (second != ret || got_again != got ||
        (room != 0 && memcmp(dest, again, room) != 0))
        fail(name, "uncompress and uncompress2 do not do the same");
    if (got > room) fail(name, "*destLen on return is more than the room");
    if (used > count) fail(name, "*sourceLen on return is more than it was");
    printf("%s %d %lu %lu ", name, ret, got, used);
    print_hex(dest, ret == Z_BUF_ERROR ? room : got);
    printf("\n");
    free(dest);
    free(again);
}

int main(int argc, char **argv) {
    int making = argc == 2 && strcmp(argv[1], "make") == 0;
    int rooms = argc == 2 && strcmp(argv[1], "room") == 0;
    int cutting = argc == 2 && strcmp(argv[1], "cut") == 0;
    unsigned char *out = malloc(ROOM);
    char *line = NULL;
    size_t size = 0;

    if (argc != 1 && !making && !rooms && !cutting)
        fail("(start)", "the argument is `make`, `room` or `cut`");
    if (out == NULL) fail("(start)", "no memory");
    while (getline(&line, &size, stdin) != -1) {
        char *name = strtok(line, " \n"), *number = NULL, *hex;
        char *in_sizes = NULL, *out_sizes = NULL;
        unsigned char *in;
        size_t count;

        if (name == NULL) continue;
        if (making || rooms) {
            number = strtok(NULL, " \n");
            if (number == NULL) fail(name, "no level or room");
        }
        if (cutting) {
            in_sizes = strtok(NULL, " \n");
            out_sizes = strtok(NULL, " \n");
            if (in_sizes == NULL || out_sizes == NULL)
                fail(name, "no sizes");
        }
        hex = strtok(NULL, " \n");
        if (hex == NULL) fail(name, "no bytes");
        in = bytes_of(name, hex, &count);
        if (making) {
            make(name, atoi(number) % 10, atoi(number) / 10, in, count);
        } else if (rooms) {
            with_room(name, strtoul(number, NULL, 10), in, count);
        } else if (cutting) {
            struct sizes ins, outs;
            read_sizes(name, in_sizes, &ins);
            read_sizes(name, out_sizes, &outs);
            printf("%s", name);
            cut(name, in, count, out, &ins, &outs);
            printf("\n");
            free(ins.of);
            free(outs.of);
        } else {
            printf("%s", name);
            whole(name, in, count, out);
            pieces(name, in, count, out);
            by_uncompress(name, in, count, out);
            printf("\n");
        }
        free(in);
    }
    free(line);
    free(out);
    return 0;
}
