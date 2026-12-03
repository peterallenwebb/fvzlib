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

int main(void) {
    unsigned char *out = malloc(ROOM);
    char *line = NULL;
    size_t size = 0;

    if (out == NULL) fail("(start)", "no memory");
    while (getline(&line, &size, stdin) != -1) {
        char *name = strtok(line, " \n"), *hex = strtok(NULL, " \n");
        unsigned char *in;
        size_t count, i;

        if (name == NULL) continue;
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
        whole(name, in, count, out);
        pieces(name, in, count, out);
        by_puff(name, in, count, out);
        printf("\n");
        free(in);
    }
    free(line);
    free(out);
    return 0;
}
