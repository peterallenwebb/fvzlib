/* Call zlib's uncompress2 on cases, and print what it gives.

   Standard input, one case to a line, three words: a name; the source
   in hexadecimal (`-` for none); and the room.  The destination has
   that many bytes, each a5 before the call.

   For each case one line: the name; the result; the destination's
   length after; the source's length after; and the destination's bytes
   after, all of them, in hexadecimal (`-` for none).

   Each buffer is allocated at its exact size, so that the address
   checker sees a byte read or written outside it. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "zlib.h"

static void die(const char *name, const char *what) {
    fprintf(stderr, "ucalls: %s: %s\n", name, what);
    exit(1);
}

static int digit(const char *name, int c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    die(name, "not a hexadecimal digit");
    return 0;
}

int main(void) {
    char *line = NULL;
    size_t cap = 0;
    while (getline(&line, &cap, stdin) > 0) {
        char *name = strtok(line, " \n");
        char *hex = strtok(NULL, " \n");
        char *room_word = strtok(NULL, " \n");
        if (name == NULL) continue;
        if (hex == NULL || room_word == NULL || strtok(NULL, " \n") != NULL)
            die(name, "a case is three words");
        if (strcmp(hex, "-") == 0) hex = "";
        size_t digits = strlen(hex);
        if (digits % 2 != 0) die(name, "half a byte");
        size_t n = digits / 2;
        size_t room = (size_t)strtoul(room_word, NULL, 10);
        /* A buffer of no bytes is the end of a buffer of one byte, so
           that the pointer is not null and any byte read or written
           through it is outside the buffer. */
        unsigned char *source_block = malloc(n ? n : 1);
        unsigned char *dest_block = malloc(room ? room : 1);
        if (source_block == NULL || dest_block == NULL) die(name, "no memory");
        unsigned char *source = n ? source_block : source_block + 1;
        unsigned char *dest = room ? dest_block : dest_block + 1;
        for (size_t i = 0; i < n; i++)
            source[i] = (unsigned char)(digit(name, hex[2 * i]) * 16
                                        + digit(name, hex[2 * i + 1]));
        memset(dest, 0xa5, room);
        uLongf dest_len = (uLongf)room;
        uLong source_len = (uLong)n;
        int result = uncompress2(dest, &dest_len, source, &source_len);
        printf("%s %d %lu %lu ", name, result, (unsigned long)dest_len,
               (unsigned long)source_len);
        if (room == 0) printf("-");
        for (size_t i = 0; i < room; i++) printf("%02x", dest[i]);
        printf("\n");
        free(source_block);
        free(dest_block);
    }
    free(line);
    return 0;
}
