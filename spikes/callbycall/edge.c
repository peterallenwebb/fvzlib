/* The window at the edge, asked of pristine zlib alone.

   The function of AnyWindow.v takes any number for the window asked
   for.  The cases of the test give it 8 to 15, and 0 for a zlib
   stream.  This asks zlib which settings inflateInit2 takes for those
   two kinds of stream, and what window it then asks the allocator for:

   - of the settings from -17 to 15 it takes -15 to -8 (raw Deflate
     with a window of 2 to that many bits), 0 and 8 to 15 (a zlib
     stream), and refuses the rest with Z_STREAM_ERROR;
   - a raw stream is then asked a window of 2 to the bits set;
   - a zlib stream whose header names the bits set is asked 2 to them;
     at 0 it is asked the window its header names; with a header one
     bit above the bits set it is refused, and asks for nothing.

   Settings above 15 are for gzip and are no part of this.

   With the argument `wrong` one expected answer is made wrong (that 7
   is taken), and the program must then fail: the Makefile runs both. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "zlib.h"

static unsigned long asked[4];
static int requests;

static voidpf grant(voidpf opaque, uInt items, uInt size) {
    (void)opaque;
    if (requests < 4) asked[requests] = (unsigned long)items * size;
    requests++;
    return malloc((size_t)items * size);
}

static void give_back(voidpf opaque, voidpf address) {
    (void)opaque;
    free(address);
}

static int failures;

static void fail(const char *what, int setting) {
    printf("edge: ERROR at the setting %d: %s\n", setting, what);
    failures++;
}

/* One stored block of one byte, not the last: after a zlib header that
   names 2 to `named` bits, or bare.  One call with room.  Returns the
   call's answer and leaves the requests made by it in `asked`. */
static int first_call(int setting, int named, unsigned long *window) {
    unsigned char in[8], out[4];
    unsigned n = 0;
    z_stream z;
    int r, before;
    memset(&z, 0, sizeof z);
    z.zalloc = grant;
    z.zfree = give_back;
    requests = 0;
    if (inflateInit2(&z, setting) != Z_OK) return -100;
    if (named) {
        unsigned cmf = ((unsigned)(named - 8) << 4) | 8;
        in[n++] = (unsigned char)cmf;
        in[n++] = (unsigned char)((31 - (cmf * 256) % 31) % 31);
    }
    in[n++] = 0x00; in[n++] = 0x01; in[n++] = 0x00;
    in[n++] = 0xfe; in[n++] = 0xff; in[n++] = 0x41;
    before = requests;
    z.next_in = in; z.avail_in = n;
    z.next_out = out; z.avail_out = sizeof out;
    r = inflate(&z, Z_NO_FLUSH);
    *window = requests == before + 1 ? asked[before < 4 ? before : 3] : 0;
    if (requests > before + 1) *window = (unsigned long)-1;
    inflateEnd(&z);
    return r;
}

int main(int argc, char **argv) {
    int wrong = argc > 1 && strcmp(argv[1], "wrong") == 0;
    int setting, taken = 0;
    unsigned long window;
    for (setting = -17; setting <= 15; setting++) {
        z_stream z;
        int expected = (setting >= -15 && setting <= -8) || setting == 0
                       || (setting >= 8 && setting <= 15)
                       || (wrong && setting == 7);
        int r;
        memset(&z, 0, sizeof z);
        z.zalloc = grant;
        z.zfree = give_back;
        r = inflateInit2(&z, setting);
        if (r == Z_OK) { taken++; inflateEnd(&z); }
        if (expected && r != Z_OK) fail("inflateInit2 does not take it", setting);
        if (!expected && r != Z_STREAM_ERROR)
            fail("inflateInit2 does not refuse it with Z_STREAM_ERROR", setting);
    }
    for (setting = 8; setting <= 15; setting++) {
        if (first_call(-setting, 0, &window) != Z_OK || window != 1UL << setting)
            fail("a raw stream is not asked a window of 2 to the bits set", -setting);
        if (first_call(setting, setting, &window) != Z_OK || window != 1UL << setting)
            fail("a zlib stream whose header names the bits set is not asked 2 to them", setting);
        if (first_call(0, setting, &window) != Z_OK || window != 1UL << setting)
            fail("at 0, a zlib stream is not asked the window its header names", setting);
        if (setting < 15
            && (first_call(setting, setting + 1, &window) != Z_DATA_ERROR || window != 0))
            fail("a header one bit above the bits set is not refused with nothing asked", setting);
        if (setting > 8
            && (first_call(setting, setting - 1, &window) != Z_OK || window != 1UL << setting))
            fail("with a header one bit below, the window is not 2 to the bits set", setting);
    }
    if (failures) return 1;
    printf("edge: of the settings from -17 to 15 inflateInit2 takes %d: -15 to -8, "
           "0, and 8 to 15; the window then asked for is 2 to the bits set, "
           "and at 0 the window the header names; a header one bit above is "
           "refused with nothing asked\n", taken);
    return 0;
}
