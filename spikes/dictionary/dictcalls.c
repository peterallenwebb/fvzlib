/* Run scripts of calls of inflate and inflateSetDictionary on pristine
   zlib, and print what each call gives.

   One script to a line, five words: a name; `raw` or `zlib`, with the
   window's bits after it if they are not 15 (`raw9`, `zlib12`; `zlib0`
   takes the window from the header); the stream
   in hexadecimal (`-` for none); which request for memory the allocator
   refuses, counted from 1 with inflateInit2's first (0 for none); and
   the calls, with commas between.
     i:N:ROOM:F   inflate, offered N bytes from the first not yet used
                  (fewer if fewer are left), room ROOM, flush n, s or f
     d:HEX        inflateSetDictionary with those bytes (`-` for none)
   For each call: i:RET:USED:WROTE:REQUESTS:TOTAL_IN:TOTAL_OUT:ADLER or
   d:RET:REQUESTS:ADLER:WAITS, where REQUESTS is how many requests for
   memory the call made.  Then all the data written, in hexadecimal.

   With `--end` as its one argument, one more word comes before the
   data when inflateInit2 returned Z_OK: e:RET:EARLY:FREED:LEFT:REQUESTS.
   RET is what inflateEnd returned.  EARLY is `early` if anything was
   given back to the allocator before inflateEnd, and `-` if not.  FREED
   is what inflateEnd gave back, in order: `s` for the first block the
   allocator granted, which is the state; `w` for the second, which is
   the window; `x` for a later one; `?` for a block that is not held;
   `-` for nothing.  LEFT is how many granted blocks are still held.
   REQUESTS is how many requests for memory inflateEnd made.

   WAITS is `w` when the dictionary is given to a raw stream that
   stands at a literal or a copy that is not yet written out, and `-`
   otherwise.  It is read from zlib's own state before the call, the
   mode LIT or MATCH, and is here for the trial only: those are the
   places where the function written out from Rocq answers nothing,
   and the trial lets it answer nothing nowhere else.  zlib's source is
   not changed; its private headers are read.

   Around each call of inflateSetDictionary the stream is given guarded
   buffers, and the run stops with an error if the call moves next_in
   or next_out, changes avail_in, avail_out, total_in, total_out or
   adler, or writes a byte of either buffer.  The collaborator's review
   of 2026-12-28 did this for one run; it is kept. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "zutil.h"
#include "inftrees.h"
#include "inflate.h"

static long requests, refuse_at;
static int report_end;

/* The blocks the allocator has granted, in order, and whether each is
   still held.  A stream asks for two at most; more is reported. */
#define HELD_MAX 8
static void *held[HELD_MAX];
static int held_n, held_live[HELD_MAX];
static char freed[4 * HELD_MAX];
static int freed_n;

static voidpf alloc(voidpf opaque, uInt items, uInt size) {
    (void)opaque;
    requests++;
    if (requests == refuse_at) return Z_NULL;
    void *p = malloc((size_t)items * size);
    if (p && held_n < HELD_MAX) { held[held_n] = p; held_live[held_n] = 1; held_n++; }
    return p;
}
/* `s` for the first block granted, which is the state; `w` for the
   second, which is the window; `x` for a later one; `?` for a block
   that is not held: one never granted, or one given back before. */
static void release(voidpf opaque, voidpf p) {
    (void)opaque;
    char c = '?';
    for (int i = 0; i < held_n; i++)
        if (held[i] == p && held_live[i]) { held_live[i] = 0; c = i == 0 ? 's' : i == 1 ? 'w' : 'x'; break; }
    if (freed_n < (int)sizeof freed - 1) freed[freed_n++] = c;
    if (c != '?') free(p);
}

static void die(const char *name, const char *what) {
    fprintf(stderr, "dictcalls: %s: %s\n", name, what);
    exit(1);
}
static int digit(const char *name, int c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    die(name, "not a hexadecimal digit");
    return 0;
}
static unsigned char *bytes_of(const char *name, const char *hex, size_t *n) {
    if (strcmp(hex, "-") == 0) hex = "";
    size_t digits = strlen(hex);
    if (digits % 2) die(name, "half a byte");
    *n = digits / 2;
    unsigned char *block = malloc(*n ? *n : 1);
    if (!block) die(name, "no memory");
    for (size_t i = 0; i < *n; i++)
        block[i] = (unsigned char)(digit(name, hex[2 * i]) * 16 + digit(name, hex[2 * i + 1]));
    return block;
}

int main(int argc, char **argv) {
    report_end = argc > 1 && strcmp(argv[1], "--end") == 0;
    char *line = NULL;
    size_t cap = 0;
    while (getline(&line, &cap, stdin) > 0) {
        char *save;
        char *name = strtok_r(line, " \n", &save);
        if (!name) continue;
        char *kind = strtok_r(NULL, " \n", &save);
        char *hex = strtok_r(NULL, " \n", &save);
        char *refuse = strtok_r(NULL, " \n", &save);
        char *calls = strtok_r(NULL, " \n", &save);
        if (!kind || !hex || !refuse || !calls) die(name, "a script is five words");
        size_t n;
        unsigned char *stream = bytes_of(name, hex, &n);
        refuse_at = strtol(refuse, NULL, 10);
        requests = 0;
        held_n = 0;
        freed_n = 0;
        z_stream z;
        memset(&z, 0, sizeof z);
        z.zalloc = alloc;
        z.zfree = release;
        int raw = strncmp(kind, "raw", 3) == 0;
        if (!raw && strncmp(kind, "zlib", 4) != 0) die(name, "a kind that is not raw or zlib");
        const char *digits = kind + (raw ? 3 : 4);
        int bits = *digits ? atoi(digits) : 15;
        int ret = inflateInit2(&z, raw ? -bits : bits);
        printf("%s init:%d", name, ret);
        size_t pos = 0, data_cap = 1024, data_len = 0;
        unsigned char *data = malloc(data_cap);
        if (ret == Z_OK) {
            char *csave;
            for (char *c = strtok_r(calls, ",", &csave); c; c = strtok_r(NULL, ",", &csave)) {
                long before = requests;
                if (c[0] == 'd') {
                    size_t dn;
                    unsigned char *d = bytes_of(name, c + 2, &dn);
                    /* a dictionary of no bytes is the end of a block of one */
                    const struct inflate_state *st = (const struct inflate_state *)z.state;
                    int waits = raw && (st->mode == LIT || st->mode == MATCH);
                    /* The stream's buffers and counters are not the
                       dictionary's business.  Guarded buffers are put in
                       place, and the run stops if the call moves a
                       pointer, changes a count or writes a byte. */
                    unsigned char guard_in[8], guard_out[8];
                    memset(guard_in, 0xa5, sizeof guard_in);
                    memset(guard_out, 0x5a, sizeof guard_out);
                    z.next_in = guard_in;
                    z.avail_in = sizeof guard_in;
                    z.next_out = guard_out;
                    z.avail_out = sizeof guard_out;
                    uLong in_before = z.total_in, out_before = z.total_out, adler_before = z.adler;
                    ret = inflateSetDictionary(&z, dn ? d : d + 1, (uInt)dn);
                    if (z.next_in != guard_in || z.avail_in != sizeof guard_in ||
                        z.next_out != guard_out || z.avail_out != sizeof guard_out ||
                        z.total_in != in_before || z.total_out != out_before || z.adler != adler_before)
                        die(name, "inflateSetDictionary changed a pointer or a counter of the stream");
                    for (size_t g = 0; g < sizeof guard_in; g++)
                        if (guard_in[g] != 0xa5 || guard_out[g] != 0x5a)
                            die(name, "inflateSetDictionary wrote to the stream's buffers");
                    printf(" d:%d:%ld:%08lx:%c", ret, requests - before, (unsigned long)z.adler,
                           waits ? 'w' : '-');
                    free(d);
                } else {
                    long offered, room;
                    char f;
                    if (sscanf(c, "i:%ld:%ld:%c", &offered, &room, &f) != 3) die(name, "a call that is not i:N:ROOM:F");
                    if ((size_t)offered > n - pos) offered = (long)(n - pos);
                    unsigned char *in = malloc(offered ? (size_t)offered : 1);
                    unsigned char *out = malloc(room ? (size_t)room : 1);
                    if (!in || !out) die(name, "no memory");
                    memcpy(in, stream + pos, (size_t)offered);
                    z.next_in = offered ? in : in + 1;
                    z.avail_in = (uInt)offered;
                    z.next_out = room ? out : out + 1;
                    z.avail_out = (uInt)room;
                    ret = inflate(&z, f == 'n' ? Z_NO_FLUSH : f == 's' ? Z_SYNC_FLUSH : Z_FINISH);
                    size_t used = (size_t)offered - z.avail_in, wrote = (size_t)room - z.avail_out;
                    pos += used;
                    while (data_len + wrote > data_cap) { data_cap *= 2; data = realloc(data, data_cap); }
                    memcpy(data + data_len, out, wrote);
                    data_len += wrote;
                    printf(" i:%d:%zu:%zu:%ld:%lu:%lu:%08lx", ret, used, wrote, requests - before,
                           (unsigned long)z.total_in, (unsigned long)z.total_out, (unsigned long)z.adler);
                    free(in);
                    free(out);
                }
            }
            int before_end = freed_n;
            long asked_before_end = requests;
            ret = inflateEnd(&z);
            if (report_end) {
                int left = 0;
                for (int i = 0; i < held_n; i++) left += held_live[i];
                freed[freed_n] = 0;
                printf(" e:%d:%s:%s:%d:%ld", ret, before_end ? "early" : "-",
                       freed_n > before_end ? freed + before_end : "-", left,
                       requests - asked_before_end);
            }
        }
        printf(" ");
        if (data_len == 0) printf("-");
        for (size_t i = 0; i < data_len; i++) printf("%02x", data[i]);
        printf("\n");
        free(data);
        free(stream);
    }
    free(line);
    return 0;
}
