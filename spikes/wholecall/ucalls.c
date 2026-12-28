/* Call zlib's uncompress2 on cases, and print what it gives, with what
   it asked of the allocator and gave back.

   Standard input, one case to a line, four words: a name; the source
   in hexadecimal (`-` for none); the room; and which request for
   memory is refused, counted from one, or 0 for none.  The destination
   has that many bytes of room, each a5 before the call.

   For each case one line: the name; the result; the destination's
   length after; the source's length after; how many requests for
   memory were made; what was given back, in order, a letter for each,
   S for the state and W for the window (`-` for nothing); and the
   destination's bytes after, all of them, in hexadecimal (`-` for
   none).

   zlib's source is unchanged.  uncompress2 uses zlib's own allocator,
   zcalloc and zcfree, and the linker is told to put the functions here
   in their place (`--wrap`), and in the place of inflate, so that each
   request and each release is seen, and the flush value that
   uncompress2 gives inflate is checked to be Z_NO_FLUSH.  The first
   request granted is the state: inflateInit2_ asks for nothing else.

   Each buffer is allocated at its exact size, so that the address
   checker sees a byte read or written outside it. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "zlib.h"

voidpf __real_zcalloc(voidpf opaque, unsigned items, unsigned size);
void __real_zcfree(voidpf opaque, voidpf ptr);
int __real_inflate(z_streamp strm, int flush);
voidpf __wrap_zcalloc(voidpf opaque, unsigned items, unsigned size);
void __wrap_zcfree(voidpf opaque, voidpf ptr);
int __wrap_inflate(z_streamp strm, int flush);

static const char *case_name = "?";
static int requests, refuse, releases;
static voidpf state_block;
static char given_back[8];

static void die(const char *name, const char *what) {
    fprintf(stderr, "ucalls: %s: %s\n", name, what);
    exit(1);
}

voidpf __wrap_zcalloc(voidpf opaque, unsigned items, unsigned size) {
    requests++;
    if (requests == refuse) return Z_NULL;
    voidpf p = __real_zcalloc(opaque, items, size);
    if (p == Z_NULL) die(case_name, "no memory");
    if (requests == 1) state_block = p;
    return p;
}

void __wrap_zcfree(voidpf opaque, voidpf ptr) {
    if (releases >= 6) die(case_name, "more than six releases");
    given_back[releases++] = ptr == state_block ? 'S' : 'W';
    given_back[releases] = 0;
    __real_zcfree(opaque, ptr);
}

int __wrap_inflate(z_streamp strm, int flush) {
    if (flush != Z_NO_FLUSH)
        die(case_name, "uncompress2 gave inflate a flush value that is not Z_NO_FLUSH");
    return __real_inflate(strm, flush);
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
        char *refuse_word = strtok(NULL, " \n");
        if (name == NULL) continue;
        if (hex == NULL || room_word == NULL || refuse_word == NULL
            || strtok(NULL, " \n") != NULL)
            die(name, "a case is four words");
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
        case_name = name;
        refuse = atoi(refuse_word);
        requests = 0;
        releases = 0;
        state_block = Z_NULL;
        given_back[0] = 0;
        int result = uncompress2(dest, &dest_len, source, &source_len);
        printf("%s %d %lu %lu %d %s ", name, result, (unsigned long)dest_len,
               (unsigned long)source_len, requests,
               releases ? given_back : "-");
        if (room == 0) printf("-");
        for (size_t i = 0; i < room; i++) printf("%02x", dest[i]);
        printf("\n");
        free(source_block);
        free(dest_block);
    }
    free(line);
    return 0;
}
