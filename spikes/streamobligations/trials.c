/* Try against pristine zlib each rule of InflateStream.v, Uncompress2.v
 * and Uncompress2Calls.v that is not the manual's own words, before it is
 * proposed.  By the owner's rule of 2026-12-25 a rule goes to the owner
 * only after it has been run as a check against zlib.
 *
 *   A  16: a call that has the rest of a whole stream in hand, and room
 *      for the rest of its data, returns Z_STREAM_END, for each of the
 *      three flush values;
 *   B  15, for a whole zlib stream: when it has all been used, all its
 *      data has been written;
 *   C  7: a call that asks for memory and is refused returns Z_MEM_ERROR,
 *      with the counters as before; a call that does not ask does not;
 *      inflate asks at most once;
 *   D  the loop of uncompr.c as Uncompress2Calls.v has it, against
 *      uncompress2 itself, with room of 0, 1, one short, exact, one over
 *      and ample;
 *   E  the life of a stream: what inflateInit2 asks for, and which pieces
 *      inflateEnd gives back;
 *   S  17: a call that returns Z_OK or Z_BUF_ERROR used all it was given
 *      or filled all the room;
 *   W  7: at most one request in a call, and only by a call that wrote;
 *   P  13: data pending and room, and something is written, for each of
 *      the three flush values; Z_FINISH is counted apart;
 *   F  15, 21 and 22, for a zlib stream whose check is spoiled or cut
 *      short.  Where its Deflate data ends is taken from the reference:
 *      four bytes before the end of the stream as zlib decoded it
 *      unspoiled.  It is not found apart from zlib;
 *   G  18, 19 and 20: every pair of first bytes, sorted into header,
 *      header with a dictionary and no header by arithmetic here, apart
 *      from zlib;
 *   H  23: the two bytes of a header are used by the call that has them
 *      in hand, at every cutting and at a refusal of the window; and
 *      each of the 32 headers that name no dictionary, alone, with no
 *      room and with room, and through uncompress2;
 *   J  the second relation's clause for a short source: every source of
 *      no more than two bytes, and each header that names a dictionary
 *      with one to three bytes after it, through uncompress2;
 *   K  24, by a stand-in.  The obligation speaks of every stream that
 *      begins with the bytes used, and no test can run through those.
 *      What is tried: at each call that goes on with input left, the
 *      stream is copied with inflateCopy, and the copy is given room for
 *      one byte and no input.  If a byte comes out, zlib had it in hand:
 *      it is checked against the reference.  If the copy answers
 *      Z_DATA_ERROR, no stream begins with what was used, and the
 *      obligation asks nothing.  Otherwise fresh copies are given one
 *      byte of input, of five values, and each must come out as it is:
 *      so it is in a stored block, and so the caller may give other
 *      bytes than those it gave before.
 *
 * Two laws are marked "zlib".  They record what zlib does where the text
 * says less, so that a change shows.
 *
 * Input on stdin: a name and the bytes in hexadecimal, one stream to a
 * line.  argv[1] is windowBits.  The reference is one call of zlib with
 * all the input and ample room.  The exit status is 1 if a law broke, a
 * cutting did not end within 100,000 calls, or a law that applies was
 * never tried.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "zlib.h"

#define OUTMAX (1u << 23)
#define INMAX (1u << 20)
#define NLAW 58
#define LIMIT 3

static unsigned long long rng = 88172645463325252ull;
static unsigned rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return (unsigned)(rng >> 16); }
/* a second sequence, for laws J and K, so that adding them leaves the
   cuttings of the laws before them as they were */
static unsigned long long rng2 = 0x9e3779b97f4a7c15ULL;
static unsigned rnd2(void) { rng2 ^= rng2 << 13; rng2 ^= rng2 >> 7; rng2 ^= rng2 << 17; return (unsigned)(rng2 >> 16); }

static const char *law_name[NLAW];
static unsigned long tried[NLAW], broke[NLAW];
static const char *cur;
static int wbits;
static unsigned long info_pending, info_wrote_at_refusal, info_pattern_wrong_for_raw;
static unsigned long info_ready, info_next_input, info_no_stream;
static unsigned long info_cut_calls, info_cut_buf, info_cut_data, info_cut_full;
/* a third sequence, for law L, so that adding it leaves the cuttings of
   the laws before it as they were */
static unsigned long long rng3 = 0xd1b54a32d192ed03ULL;
static unsigned rnd3(void) { rng3 ^= rng3 << 13; rng3 ^= rng3 >> 7; rng3 ^= rng3 << 17; return (unsigned)(rng3 >> 16); }

static void say(int law, int ok, const char *fmt, long a, long b, long c) {
    tried[law]++;
    if (ok) return;
    if (broke[law]++ < LIMIT) { printf("  BROKEN %s [%s]: ", law_name[law], cur); printf(fmt, a, b, c); printf("\n"); }
}

static int asks, fail_at, frees, state_frees, window_frees;
static voidpf the_state;
static voidpf za(voidpf o, uInt items, uInt size) { (void)o; asks++; if (asks == fail_at) return Z_NULL; return malloc((size_t)items * size); }
static void zf(voidpf o, voidpf p) { (void)o; frees++; if (p == the_state) state_frees++; else window_frees++; free(p); }

static void start(z_stream *z, int fail) {
    memset(z, 0, sizeof *z); asks = 0; frees = 0; state_frees = 0; window_frees = 0; fail_at = fail; z->zalloc = za; z->zfree = zf;
    if (inflateInit2(z, wbits) != Z_OK) { printf("init failed\n"); exit(2); }
    the_state = (voidpf)z->state;
}

/* what holds of every call, whatever the stream: the stopping rule, and when memory is asked for */
static void every_call(int ret, unsigned a, unsigned used, unsigned b, unsigned w, int asked) {
    if (ret == Z_OK || ret == Z_BUF_ERROR)
        say(27, used == a || w == b, "stopped with %ld of the input left and %ld of the room (returned %ld)", (long)(a - used), (long)(b - w), ret);
    say(28, asked <= 1, "asked for memory %ld times in one call", asked, 0, 0);
    if (asked) say(29, w > 0, "asked for memory in a call that wrote nothing", 0, 0, 0);
    if (asked) say(30, ret != Z_DATA_ERROR, "asked for memory and returned %ld", ret, 0, 0);
}

static unsigned char *in, *refout, *out;
static size_t n;
static int term; static unsigned long termin, reflen;

static void reference(void) {
    z_stream z; int ret;
    start(&z, 0);
    z.next_in = in; z.avail_in = (uInt)n; z.next_out = refout; z.avail_out = OUTMAX;
    ret = inflate(&z, Z_NO_FLUSH);
    if (ret == Z_OK) { ret = inflate(&z, Z_NO_FLUSH); if (ret != Z_BUF_ERROR) { printf("reference: unexpected %d [%s]\n", ret, cur); exit(2); } ret = 0; }
    term = ret; termin = z.total_in; reflen = z.total_out;
    inflateEnd(&z);
}

/* K: obligation 24 by a stand-in, at a call that went on with input left.
   [wrote] is all that has been written.  The counters of the allocator are
   put back, since inflateCopy asks it for memory. */
static void unread(z_stream *z, unsigned long wrote) {
    int s_asks = asks, s_frees = frees, s_sf = state_frees, s_wf = window_frees, s_fail = fail_at;
    z_stream c; unsigned char o1[1], v[5], one; int r, i, ok = 1; unsigned w;
    fail_at = 0;
    if (inflateCopy(&c, z) != Z_OK) { printf("inflateCopy failed\n"); exit(2); }
    c.next_in = z->next_in; c.avail_in = 0; c.next_out = o1; c.avail_out = 1;
    r = inflate(&c, Z_NO_FLUSH); w = 1 - c.avail_out;
    inflateEnd(&c);
    if (w == 1) {
        info_ready++;
        say(53, z->avail_out == 0, "input left, a byte in hand, and %ld of the room left", (long)z->avail_out, 0, 0);
        if (wrote < reflen) say(54, o1[0] == refout[wrote], "the byte in hand is %ld and the data has %ld", o1[0], refout[wrote], 0);
    } else if (r == Z_DATA_ERROR) {
        info_no_stream++;
        say(53, z->avail_out == 0, "input left, no stream begins, and %ld of the room left", (long)z->avail_out, 0, 0);
    } else {
        info_next_input++;
        v[0] = z->next_in[0]; v[1] = (unsigned char)~v[0]; v[2] = 0; v[3] = 0xff; v[4] = (unsigned char)rnd2();
        for (i = 0; i < 5; i++) {
            if (inflateCopy(&c, z) != Z_OK) { printf("inflateCopy failed\n"); exit(2); }
            one = v[i]; c.next_in = &one; c.avail_in = 1; c.next_out = o1; c.avail_out = 1;
            r = inflate(&c, Z_NO_FLUSH);
            if (!(c.avail_out == 0 && c.avail_in == 0 && o1[0] == v[i] && (r == Z_OK || r == Z_STREAM_END))) ok = 0;
            inflateEnd(&c);
        }
        say(53, ok && z->avail_out == 0, "input left, no byte in hand, and the next byte of input does not come out as it is (returned %ld)", r, 0, 0);
    }
    asks = s_asks; frees = s_frees; state_frees = s_sf; window_frees = s_wf; fail_at = s_fail;
}

static unsigned piece(void) {
    static const unsigned sizes[] = {0, 1, 1, 2, 3, 5, 8, 257, 258, 259, 300};
    unsigned r = rnd() % 14;
    return r < 11 ? sizes[r] : rnd() % 2000;
}

/* A and B, and the count of asks, over one random cutting. */
static void cutting(int flush_kind) {
    z_stream z; size_t pos = 0; unsigned long wrote = 0; int ret = Z_OK, calls = 0, a0;
    start(&z, 0); a0 = asks;
    while (calls++ < 100000) {
        unsigned a = piece(), b = piece(); int flush, have_end, before = asks, data_in;
        unsigned long tin_b = z.total_in, tout_b = z.total_out;
        if (a > n - pos) a = (unsigned)(n - pos);
        if (b > OUTMAX - wrote) b = (unsigned)(OUTMAX - wrote);
        flush = flush_kind == 0 ? Z_NO_FLUSH : flush_kind == 1 ? Z_SYNC_FLUSH : (rnd() % 3 == 0 ? Z_FINISH : Z_NO_FLUSH);
        z.next_in = in + pos; z.avail_in = a; z.next_out = out + wrote; z.avail_out = b;
        ret = inflate(&z, flush);
        /* obligation 23: with two bytes or more in hand, the first two are used */
        if (wbits > 0 && pos < 2 && pos + a >= 2)
            say(50, pos + a - z.avail_in >= 2, "a header in hand: %ld used before, %ld used now of %ld given",
                (long)pos, (long)(a - z.avail_in), (long)a);
        every_call(ret, a, a - z.avail_in, b, b - z.avail_out, asks - before);
        /* draining: all the Deflate data has been used, some is not yet written, and there is room */
        data_in = term == Z_STREAM_END && (wbits > 0 ? pos + 4 >= termin : pos == termin);
        if (data_in && wrote < reflen && b > 0)
            say(flush == Z_FINISH ? 57 : 31, b - z.avail_out > 0, "data pending and room, and nothing written (returned %ld)", ret, 0, 0);
        pos += a - z.avail_in; wrote += b - z.avail_out;
        if ((ret == Z_OK || ret == Z_BUF_ERROR) && z.avail_in > 0) unread(&z, wrote);
        have_end = term == Z_STREAM_END && tin_b + a >= termin && tout_b + b >= reflen;
        if (have_end) say(0, ret == Z_STREAM_END, "returned %ld with the rest of the stream and room in hand (flush %ld)", ret, flush, 0);
        if (term == Z_STREAM_END && z.total_in == termin) {
            if (wbits > 0) say(1, z.total_out == reflen, "whole stream used, %ld of %ld written", (long)z.total_out, (long)reflen, 0);
            else if (z.total_out != reflen) info_pending++;
            if (z.total_out == reflen) say(2, ret == Z_STREAM_END, "all used and all written, returned %ld", ret, 0, 0);
        }
        if (ret != Z_OK && ret != Z_BUF_ERROR) break;
        /* the loop stops at Z_BUF_ERROR only if it gave room and has no input left */
        if (ret == Z_BUF_ERROR && pos == n && b > 0 && flush != Z_FINISH) break;
        if (ret == Z_BUF_ERROR && pos == n && b > 0 && term != Z_STREAM_END) break;
    }
    if (calls > 100000) say(46, 0, "a cutting did not end in 100000 calls", 0, 0, 0);
    say(3, asks - a0 <= 1, "inflate asked for memory %ld times", asks - a0, 0, 0);
    if (term) say(4, ret == term && wrote == reflen && pos == termin, "ended %ld with %ld written, %ld used", ret, (long)wrote, (long)pos);
    { int e = inflateEnd(&z); say(24, e == Z_OK && state_frees == 1 && window_frees == asks - a0 && a0 == 1, "inflateEnd returned %ld; freed the state %ld times and the window %ld times", e, state_frees, window_frees); }
}

/* C: the allocation of the window refused, over one random cutting. */
static void refusal(void) {
    z_stream z; size_t pos = 0; unsigned long wrote = 0; int ret = Z_OK, calls = 0;
    start(&z, 2);
    while (calls++ < 100000) {
        unsigned a = piece(), b = piece(), used, w; int before = asks;
        unsigned long tin_b = z.total_in, tout_b = z.total_out, ad_b = z.adler;
        if (a > n - pos) a = (unsigned)(n - pos);
        if (b > OUTMAX - wrote) b = (unsigned)(OUTMAX - wrote);
        z.next_in = in + pos; z.avail_in = a; z.next_out = out + wrote; z.avail_out = b;
        ret = inflate(&z, Z_NO_FLUSH);
        /* obligation 23: with two bytes or more in hand, the first two are used */
        if (wbits > 0 && pos < 2 && pos + a >= 2)
            say(50, pos + a - z.avail_in >= 2, "a header in hand: %ld used before, %ld used now of %ld given",
                (long)pos, (long)(a - z.avail_in), (long)a);
        used = a - z.avail_in; w = b - z.avail_out; pos += used; wrote += w;
        every_call(ret, a, used, b, w, asks - before);
        if (asks > before) {
            say(5, ret == Z_MEM_ERROR, "refused, and returned %ld", ret, 0, 0);
            say(6, z.total_in == tin_b && z.total_out == tout_b && z.adler == ad_b, "refused, and the counters moved: %ld %ld", (long)z.total_in, (long)z.total_out, 0);
            if (w) info_wrote_at_refusal++;
            say(7, memcmp(out, refout, wrote) == 0 && wrote <= reflen, "refused, and what was written is not the reference's", 0, 0, 0);
            /* again: the same, and nothing done */
            z.next_in = in + pos; z.avail_in = (uInt)(n - pos); z.next_out = out + wrote; z.avail_out = 64;
            before = asks; ret = inflate(&z, Z_NO_FLUSH);
            say(8, ret == Z_MEM_ERROR && z.avail_in == (uInt)(n - pos) && z.avail_out == 64 && asks == before && z.total_in == tin_b && z.total_out == tout_b,
                "after the refusal, returned %ld", ret, 0, 0);
            break;
        }
        say(9, ret != Z_MEM_ERROR, "Z_MEM_ERROR from a call that asked for nothing", 0, 0, 0);
        if (ret != Z_OK && ret != Z_BUF_ERROR) break;
        if (ret == Z_BUF_ERROR && pos == n) break;
    }
    /* granted: the state, and not the window if it was asked for */
    if (calls > 100000) say(46, 0, "a cutting did not end in 100000 calls", 0, 0, 0);
    { int e = inflateEnd(&z); say(25, e == Z_OK && state_frees == 1 && window_frees == 0, "after a refusal, inflateEnd returned %ld; freed the state %ld times and the window %ld times", e, state_frees, window_frees); }
}

/* D: the loop of uncompr.c, for lengths that fit an unsigned. */
static int pattern(unsigned long room, unsigned long *used, unsigned long *wrote) {
    z_stream z; int err, turns = 0; unsigned long len = n, left = room;
    start(&z, 0);
    z.next_in = in; z.avail_in = 0; z.next_out = out; z.avail_out = 0;
    do {
        if (z.avail_out == 0) { z.avail_out = (uInt)left; left -= z.avail_out; }
        if (z.avail_in == 0) { z.avail_in = (uInt)len; len -= z.avail_in; }
        err = inflate(&z, Z_NO_FLUSH);
    } while (err == Z_OK && ++turns < 100000);
    if (turns >= 100000) say(46, 0, "the loop of uncompr.c did not end in 100000 calls", 0, 0, 0);
    len += z.avail_in; left += z.avail_out;
    *used = n - len; *wrote = room - left;
    inflateEnd(&z);
    return err == Z_STREAM_END ? Z_OK : err == Z_NEED_DICT ? Z_DATA_ERROR : err == Z_BUF_ERROR && len == 0 ? Z_DATA_ERROR : err;
}

static void patterns(void) {
    unsigned long rooms[8], used, wrote; int i, k = 0, r;
    rooms[k++] = 0; rooms[k++] = 1;
    if (reflen > 1) rooms[k++] = reflen - 1;
    rooms[k++] = reflen; rooms[k++] = reflen + 1; rooms[k++] = reflen + 100;
    for (i = 0; i < k; i++) {
        unsigned long R = rooms[i];
        r = pattern(R, &used, &wrote);
        if (wbits == 15) {
            uLongf dl = R; uLong sl = (uLong)n; int u = uncompress2(out, &dl, in, &sl);
            say(10, u == r && dl == wrote && sl == used, "uncompress2 returned %ld, the pattern %ld (room %ld)", u, r, (long)R);
        }
        say(11, used <= n && wrote <= R, "lengths out of bounds", 0, 0, 0);
        say(12, memcmp(out, refout, wrote) == 0 && wrote <= reflen, "what was written is not the reference's", 0, 0, 0);
        if (r == Z_BUF_ERROR) say(13, wrote == R && used < n, "Z_BUF_ERROR with %ld of %ld written and %ld used", (long)wrote, (long)R, (long)used);
        if (r == Z_OK) say(14, term == Z_STREAM_END && used == termin && wrote == reflen, "Z_OK with %ld used, %ld written", (long)used, (long)wrote, 0);
        if (term == Z_STREAM_END && wbits > 0) {
            if (R >= reflen) say(15, r == Z_OK, "a stream and room %ld for %ld: returned %ld", (long)R, (long)reflen, r);
            else say(16, r == Z_BUF_ERROR, "a stream and room %ld for %ld: returned %ld", (long)R, (long)reflen, r);
        }
        if (term == Z_STREAM_END && wbits < 0 && r == Z_DATA_ERROR) info_pattern_wrong_for_raw++;
        if (r == Z_DATA_ERROR && wbits > 0) say(17, term != Z_STREAM_END, "Z_DATA_ERROR for a stream (room %ld of %ld)", (long)R, (long)reflen, 0);
        if (term == Z_NEED_DICT) say(18, r == Z_DATA_ERROR && used == 6 && wrote == 0, "a dictionary header: returned %ld, used %ld, wrote %ld", r, (long)used, (long)wrote);
        say(19, r != Z_MEM_ERROR, "Z_MEM_ERROR with nothing refused", 0, 0, 0);
        /* two bytes that are no header: the reference stopped at them, having written nothing */
        if (wbits > 0 && term == Z_DATA_ERROR && termin == 2 && reflen == 0)
            say(20, r == Z_DATA_ERROR && used == 2 && wrote == 0, "no header: returned %ld, used %ld, wrote %ld", r, (long)used, (long)wrote);
        /* bad data after W bytes: with more room than W it is reported; with less, the room runs out first */
        if (term == Z_DATA_ERROR && R > reflen) say(21, r == Z_DATA_ERROR && used == termin && wrote == reflen, "bad data and room to spare: returned %ld, used %ld, wrote %ld", r, (long)used, (long)wrote);
        if (term == Z_DATA_ERROR && R < reflen) say(22, r == Z_BUF_ERROR && wrote == R, "bad data and too little room: returned %ld", r, 0, 0);
        if (term == 0 && R > reflen) say(23, r == Z_DATA_ERROR && used == n && wrote == reflen, "incomplete and room to spare: returned %ld, used %ld", r, (long)used, 0);
    }
}

/* F: a zlib stream whose check is wrong or cut short.  Where its Deflate
 * data ends, and what the data is, are known from the stream before it was
 * spoiled, not from what zlib says of the spoiled one.  The room at a
 * call is a piece (room_kind 0), exactly what is left of the data (1), or
 * a byte more than that (2). */
static void spoiled_cutting(size_t body_end, int flush_kind, int whole_check, int room_kind) {
    z_stream z; size_t pos = 0; unsigned long wrote = 0; int ret = Z_OK, calls = 0;
    start(&z, 0);
    while (calls++ < 100000) {
        unsigned a = piece(), b = piece(), used, w; int flush, before = asks, in_hand, data_hand; size_t reach;
        if (a > n - pos) a = (unsigned)(n - pos);
        if (room_kind) b = (unsigned)(reflen - wrote) + (room_kind == 2);
        if (b > OUTMAX - wrote) b = (unsigned)(OUTMAX - wrote);
        flush = flush_kind == 0 ? Z_NO_FLUSH : flush_kind == 1 ? Z_SYNC_FLUSH : (rnd() % 3 == 0 ? Z_FINISH : Z_NO_FLUSH);
        /* obligation 21: the whole wrong check in hand, and room for what is left of the data */
        in_hand = whole_check && pos + a >= body_end + 4 && wrote + b >= reflen;
        /* obligations 21 and 22 together: the rest of the data in hand, and room for it */
        data_hand = pos + a >= body_end && wrote + b >= reflen;
        reach = pos + a < body_end + 4 ? pos + a : body_end + 4;
        z.next_in = in + pos; z.avail_in = a; z.next_out = out + wrote; z.avail_out = b;
        ret = inflate(&z, flush);
        /* obligation 23: with two bytes or more in hand, the first two are used */
        if (wbits > 0 && pos < 2 && pos + a >= 2)
            say(50, pos + a - z.avail_in >= 2, "a header in hand: %ld used before, %ld used now of %ld given",
                (long)pos, (long)(a - z.avail_in), (long)a);
        used = a - z.avail_in; w = b - z.avail_out;
        every_call(ret, a, used, b, w, asks - before);
        if (data_hand) say(48, wrote + w == reflen && pos + used == reach, "the rest of the data in hand, with room: %ld written of %ld, %ld short of the check bytes given", (long)(wrote + w), (long)reflen, (long)reach - (long)(pos + used));
        /* obligation 22: the data in hand and room for it, and fewer than four
           bytes after it in all that has been used and is given.  All given is
           used, all the data is written, and the return is the one that
           obligation 9 names. */
        if (data_hand && pos + a < body_end + 4)
            say(49, ret == (flush == Z_FINISH || (used == 0 && w == 0) ? Z_BUF_ERROR : Z_OK) && wrote + w == reflen && used == a,
                "fewer than four bytes of check in hand, data in hand, room: returned %ld, %ld used of %ld given", ret, (long)used, (long)a);
        if (pos >= body_end && wrote < reflen && b > 0)
            say(flush == Z_FINISH ? 57 : 31, w > 0, "data pending and room, and nothing written (returned %ld)", ret, 0, 0);
        pos += used; wrote += w;
        if ((ret == Z_OK || ret == Z_BUF_ERROR) && z.avail_in > 0) unread(&z, wrote);
        say(32, wrote <= reflen && memcmp(out, refout, wrote) == 0, "what was written is not the beginning of the data", 0, 0, 0);
        if (pos > body_end) say(33, wrote == reflen, "a byte of the check used with %ld of %ld written", (long)wrote, (long)reflen, 0);
        say(34, pos <= body_end + 4, "%ld bytes used after the data", (long)(pos - body_end), 0, 0);
        say(35, ret != Z_STREAM_END && ret != Z_NEED_DICT && ret != Z_MEM_ERROR, "returned %ld", ret, 0, 0);
        if (ret == Z_DATA_ERROR) say(36, whole_check && pos == body_end + 4 && wrote == reflen, "Z_DATA_ERROR with %ld used and %ld written", (long)pos, (long)wrote, 0);
        if (whole_check && pos == body_end + 4) say(37, ret == Z_DATA_ERROR, "the wrong check all used, and returned %ld", ret, 0, 0);
        if (in_hand) say(47, ret == Z_DATA_ERROR && pos == body_end + 4 && wrote == reflen, "a whole wrong check in hand, with room: returned %ld, %ld used after the data, %ld written", ret, (long)pos - (long)body_end, (long)wrote);
        if (ret != Z_OK && ret != Z_BUF_ERROR) break;
        if (ret == Z_BUF_ERROR && pos == n && (b > 0 || wrote == reflen)) break;
    }
    if (calls > 100000) say(46, 0, "a cutting did not end in 100000 calls", 0, 0, 0);
    inflateEnd(&z);
}

static void spoiled(void) {
    size_t n0 = n, body_end; int v, i; unsigned char keep[6];
    if (wbits <= 0 || term != Z_STREAM_END || termin < 6 || termin + 2 > INMAX) return;
    /* where the data ends is taken from the reference: four bytes before
       the end of the stream as zlib decoded it unspoiled */
    body_end = termin - 4; memcpy(keep, in + body_end, 6);
    for (v = 0; v < 6; v++) {
        unsigned long rooms[4], used, wrote; int k = 0, r;
        if (v == 0) { n = termin; in[termin - 1] ^= 1; }
        else if (v == 1) { n = termin; in[body_end] ^= 0x80; }
        else n = body_end + (size_t)(v - 2);
        /* after a whole wrong check, two bytes more: they have to be left */
        if (v < 2) { in[n++] = 0xab; in[n++] = 0xcd; }
        for (i = 0; i < 6; i++) spoiled_cutting(body_end, i % 3, v < 2, 0);
        for (i = 0; i < 6; i++) spoiled_cutting(body_end, i % 3, v < 2, 1 + i / 3);
        /* the loop of uncompr.c on it */
        rooms[k++] = 0; if (reflen > 1) rooms[k++] = reflen - 1; rooms[k++] = reflen; rooms[k++] = reflen + 1;
        for (i = 0; i < k; i++) {
            r = pattern(rooms[i], &used, &wrote);
            say(38, wrote <= reflen && memcmp(out, refout, wrote) == 0 && used <= body_end + 4 && (used <= body_end || wrote == reflen),
                "the pattern on a spoiled check: used %ld, wrote %ld (room %ld)", (long)used, (long)wrote, (long)rooms[i]);
            /* with too little room: Z_BUF_ERROR while input is left; but all the Deflate data can be used with output pending, and then it is Z_DATA_ERROR */
            say(39, r == (rooms[i] >= reflen || used == n ? Z_DATA_ERROR : Z_BUF_ERROR), "the pattern on a spoiled check returned %ld (room %ld of %ld)", r, (long)rooms[i], (long)reflen);
            if (rooms[i] >= reflen) say(40, wrote == reflen && used == (v < 2 ? termin : n), "the pattern on a spoiled check, with room: used %ld of %ld, wrote %ld", (long)used, (long)n, (long)wrote);
        }
        memcpy(in + body_end, keep, 6); n = n0;
    }
}

/* G: every pair of bytes as a header.  Whether the pair is a header, and
 * whether it names a dictionary, is worked out here from RFC 1950, not
 * taken from zlib. */
static void header_run(const unsigned char *bytes, int len, int need, int expect, unsigned long id, const int *cut, int room, int flush) {
    z_stream z; unsigned char o[4]; int pos = 0, i, ret = Z_OK, done = 0;
    start(&z, 0);
    for (i = 0; pos < len && !done && i < 8; i++) {
        int a = cut[i] > len - pos ? len - pos : cut[i], before = asks, used, w;
        z.next_in = (Bytef *)bytes + pos; z.avail_in = (uInt)a; z.next_out = o; z.avail_out = (uInt)room;
        ret = inflate(&z, flush);
        used = a - (int)z.avail_in; w = room - (int)z.avail_out;
        every_call(ret, (unsigned)a, (unsigned)used, (unsigned)room, (unsigned)w, asks - before);
        if (pos + a >= need) {
            /* the header is in hand */
            if (expect == Z_NEED_DICT)
                say(41, ret == Z_NEED_DICT && pos + used == 6 && w == 0 && asks == before && z.adler == id, "a dictionary header in hand: returned %ld, %ld used, %ld written", ret, pos + used, w);
            else
                say(42, ret == Z_DATA_ERROR && pos + used == 2 && w == 0 && asks == before, "no header in hand: returned %ld, %ld used, %ld written", ret, pos + used, w);
            done = 1;
        } else {
            say(43, ret == (flush == Z_FINISH || a == 0 ? Z_BUF_ERROR : Z_OK) && used == a && w == 0 && asks == before, "part of a header: returned %ld, %ld of %ld used", ret, used, a);
        }
        pos += used;
    }
    if (!done) say(46, 0, "the pieces of a header ran out before the header was in hand", 0, 0, 0);
    inflateEnd(&z);
}

/* H: a header that names no dictionary, alone.  Both bytes are used by
 * the call that has them in hand, whatever the room and the flush value,
 * and nothing is written; a call given nothing more does nothing; and
 * uncompress2 answers Z_DATA_ERROR with two bytes used and none written,
 * whatever the room.  With no room this is the run the collaborator's
 * review of 2026-12-26 gave. */
static void plain_run(const unsigned char *b, int first, int room, int flush) {
    z_stream z; unsigned char o[4]; int pos = 0, ret, before, used, w, a;
    start(&z, 0);
    if (first) {
        before = asks; z.next_in = (Bytef *)b; z.avail_in = 1; z.next_out = o; z.avail_out = (uInt)room;
        ret = inflate(&z, flush); used = 1 - (int)z.avail_in; w = room - (int)z.avail_out;
        every_call(ret, 1, (unsigned)used, (unsigned)room, (unsigned)w, asks - before);
        say(43, ret == (flush == Z_FINISH ? Z_BUF_ERROR : Z_OK) && used == 1 && w == 0 && asks == before, "part of a header: returned %ld, %ld of %ld used", ret, used, 1);
        pos += used;
    }
    a = 2 - pos; before = asks;
    z.next_in = (Bytef *)b + pos; z.avail_in = (uInt)a; z.next_out = o; z.avail_out = (uInt)room;
    ret = inflate(&z, flush); used = a - (int)z.avail_in; w = room - (int)z.avail_out;
    every_call(ret, (unsigned)a, (unsigned)used, (unsigned)room, (unsigned)w, asks - before);
    say(50, pos + used >= 2, "a header in hand: %ld used before, %ld used now of %ld given", pos, used, a);
    say(51, ret == (flush == Z_FINISH ? Z_BUF_ERROR : Z_OK) && pos + used == 2 && w == 0 && asks == before, "a plain header alone: returned %ld, %ld used in all, %ld written", ret, pos + used, w);
    before = asks; z.avail_in = 0; z.next_out = o; z.avail_out = (uInt)room;
    ret = inflate(&z, flush); w = room - (int)z.avail_out;
    every_call(ret, 0, 0, (unsigned)room, (unsigned)w, asks - before);
    say(51, ret == Z_BUF_ERROR && z.avail_in == 0 && w == 0 && asks == before, "a plain header alone, then nothing given: returned %ld, %ld written", ret, w, 0);
    inflateEnd(&z);
}

static void plain_uncompress(const unsigned char *b) {
    static const unsigned long caps[3] = {0, 1, 64};
    unsigned char o[64]; int i;
    for (i = 0; i < 3; i++) {
        uLong m = caps[i], used = 2; int r = uncompress2(o, &m, b, &used);
        say(51, r == Z_DATA_ERROR && used == 2 && m == 0, "uncompress2 of a plain header alone: returned %ld, %ld used, %ld written", r, (long)used, (long)m);
    }
}

/* J: a short source, through uncompress2, with room of 0, 1 and 64. */
static void short_source(const unsigned char *b, int len) {
    static const unsigned long caps[3] = {0, 1, 64};
    unsigned char o[64], src[8]; int i;
    memcpy(src, b, (size_t)len);
    for (i = 0; i < 3; i++) {
        uLong m = caps[i], used = (uLong)len; int r = uncompress2(o, &m, src, &used);
        say(52, r == Z_DATA_ERROR && used == (uLong)len && m == 0, "uncompress2 of a short source: returned %ld, %ld used, %ld written", r, (long)used, (long)m);
    }
}

/* L: the clause of the second relation that says "buffer error" is said
   only where more room is needed.  The clause is of every stream that
   begins with the bytes used, and that cannot be run.  Here the source
   is a zlib stream cut short, so the stream itself is one that begins
   with the bytes used, whatever they are: the room must be less than
   its data.  The rooms are chosen about what the cut source gives when
   it has room, which is where a stop with input left would show. */
static void cut_sources(void) {
    unsigned long cuts[40], gives; int k = 0, i, j;
    if (wbits != 15 || term != Z_STREAM_END || n < 3) return;
    if (n <= 24) { for (i = 1; i < (int)n; i++) cuts[k++] = (unsigned long)i; }
    else {
        for (i = 0; i < 16; i++) cuts[k++] = 1 + rnd3() % (n - 1);
        for (i = 1; i <= 6; i++) cuts[k++] = n - (unsigned long)i;
    }
    for (i = 0; i < k; i++) {
        unsigned long c = cuts[i], rooms[8]; int m = 0;
        { uLongf dl = reflen + 1; uLong sl = (uLong)c; (void)uncompress2(out, &dl, in, &sl); gives = dl; }
        rooms[m++] = 0; rooms[m++] = 1;
        if (gives > 1) rooms[m++] = gives - 1;
        rooms[m++] = gives; rooms[m++] = gives + 1;
        if (reflen > 1) rooms[m++] = reflen - 1;
        rooms[m++] = reflen; rooms[m++] = reflen + 1;
        for (j = 0; j < m; j++) {
            unsigned long R = rooms[j]; uLongf dl = R; uLong sl = (uLong)c; int u = uncompress2(out, &dl, in, &sl);
            info_cut_calls++;
            if (u == Z_DATA_ERROR) info_cut_data++;
            if (u != Z_BUF_ERROR) continue;
            info_cut_buf++;
            if (R + 1 >= reflen) info_cut_full++;
            say(55, R < reflen, "a source cut at %ld: Z_BUF_ERROR with room %ld for data of %ld", (long)c, (long)R, (long)reflen);
            say(56, R < gives, "a source cut at %ld: Z_BUF_ERROR with room %ld, where the source gives %ld", (long)c, (long)R, (long)gives);
        }
    }
}

static void short_sources(void) {
    unsigned char b[6]; int cmf, flg, k, x;
    cur = "short sources";
    short_source(b, 0);
    for (cmf = 0; cmf < 256; cmf++) {
        b[0] = (unsigned char)cmf; short_source(b, 1);
        for (flg = 0; flg < 256; flg++) {
            b[1] = (unsigned char)flg; short_source(b, 2);
            if ((cmf & 15) == 8 && (cmf >> 4) <= 7 && (cmf * 256 + flg) % 31 == 0 && ((flg >> 5) & 1))
                /* a header that names a dictionary, and one to three bytes of the identifier */
                for (k = 1; k <= 3; k++) for (x = 0; x < 256; x++) {
                    b[2] = (unsigned char)(k == 1 ? (unsigned)x : rnd2()); b[3] = (unsigned char)(k == 2 ? (unsigned)x : rnd2()); b[4] = (unsigned char)x;
                    short_source(b, 2 + k);
                }
        }
    }
}

static void headers(void) {
    /* the last has pieces of no bytes: a call given nothing, with part of a header in hand */
    static const int cuts[6][8] = {{7, 7, 7, 7, 7, 7, 7, 7}, {1, 1, 1, 1, 1, 1, 1, 1}, {0, 1, 0, 1, 0, 7, 7, 7}, {2, 4, 1, 1, 1, 1, 1, 1}, {5, 1, 1, 1, 1, 1, 1, 1}, {1, 6, 1, 1, 1, 1, 1, 1}};
    static const int flushes[3] = {Z_NO_FLUSH, Z_SYNC_FLUSH, Z_FINISH};
    static const unsigned long ids[3] = {0x01020304ul, 0ul, 0xfffffffful};
    unsigned long none = 0, dict = 0, plain = 0; int cmf, flg, c, f, room, d;
    cur = "headers";
    for (cmf = 0; cmf < 256; cmf++) for (flg = 0; flg < 256; flg++) {
        int is_header = (cmf & 15) == 8 && (cmf >> 4) <= 7 && (cmf * 256 + flg) % 31 == 0;
        int fdict = (flg >> 5) & 1;
        unsigned char b[7];
        b[0] = (unsigned char)cmf; b[1] = (unsigned char)flg;
        if (!is_header) {
            none++; b[2] = 0x4b; b[3] = 0x4c; b[4] = 4; b[5] = 0; b[6] = 1;
            for (c = 0; c < 3; c++) for (f = 0; f < 3; f++) for (room = 0; room < 2; room++)
                header_run(b, 7, 2, Z_DATA_ERROR, 0, cuts[c], room, flushes[f]);
        } else if (fdict) {
            dict++;
            for (d = 0; d < 3; d++) {
                b[2] = (unsigned char)(ids[d] >> 24); b[3] = (unsigned char)(ids[d] >> 16); b[4] = (unsigned char)(ids[d] >> 8); b[5] = (unsigned char)ids[d]; b[6] = 0x4b;
                for (c = 0; c < 6; c++) for (f = 0; f < 3; f++) for (room = 0; room < 2; room++)
                    header_run(b, 7, 6, Z_NEED_DICT, ids[d], cuts[c], room, flushes[f]);
            }
        } else {
            plain++;
            for (c = 0; c < 2; c++) for (f = 0; f < 3; f++) for (room = 0; room < 2; room++)
                plain_run(b, c, room, flushes[f]);
            plain_uncompress(b);
        }
    }
    say(44, none == 65470 && dict == 34 && plain == 32, "pairs: %ld no header, %ld with a dictionary, %ld plain", (long)none, (long)dict, (long)plain);
}

int main(int argc, char **argv) {
    static char line[200000], name[256]; unsigned long streams = 0; int i;
    wbits = argc > 1 ? atoi(argv[1]) : 15;
    law_name[0] = "A the end is reached when the rest of the stream and room are in hand";
    law_name[1] = "B zlib stream: whole stream used means all its data written";
    law_name[2] = "  all used and all written means Z_STREAM_END";
    law_name[3] = "C inflate asks for memory at most once";
    law_name[4] = "  every cutting ends as the reference";
    law_name[5] = "C a refused call returns Z_MEM_ERROR";
    law_name[6] = "C at a refusal the counters are as before";
    law_name[7] = "  at a refusal what was written is right";
    law_name[8] = "C after a refusal: Z_MEM_ERROR, nothing done, nothing asked";
    law_name[9] = "C no Z_MEM_ERROR from a call that asked for nothing";
    law_name[10] = "D the pattern is uncompress2";
    law_name[11] = "D lengths within bounds";
    law_name[12] = "D what is written is the beginning of the data";
    law_name[13] = "D Z_BUF_ERROR only with a full destination and input left";
    law_name[14] = "D Z_OK only for a stream, with its lengths";
    law_name[15] = "D zlib stream with room: Z_OK";
    law_name[16] = "D zlib stream without room: Z_BUF_ERROR";
    law_name[17] = "D zlib: Z_DATA_ERROR only where no stream begins";
    law_name[18] = "D a dictionary header: Z_DATA_ERROR, six used, whatever the room";
    law_name[19] = "D no Z_MEM_ERROR";
    law_name[20] = "D two bytes that are no header: Z_DATA_ERROR, two used, whatever the room";
    law_name[21] = "D bad data, room to spare: Z_DATA_ERROR, as the reference";
    law_name[22] = "D bad data, too little room: Z_BUF_ERROR";
    law_name[23] = "D incomplete, room to spare: Z_DATA_ERROR, all used";
    law_name[24] = "E inflateInit2 asks once; inflateEnd frees all that was granted, once";
    law_name[25] = "E after a refused window, inflateEnd frees the state alone";
    law_name[26] = "E inflateInit2 refused: Z_MEM_ERROR, nothing to free";
    law_name[27] = "S Z_OK or Z_BUF_ERROR: all the input used or all the room filled";
    law_name[28] = "W at most one request for memory in a call";
    law_name[29] = "W memory is asked for only by a call that wrote something";
    law_name[30] = "W memory is not asked for by a call that returns Z_DATA_ERROR";
    law_name[31] = "P data pending and room: something is written";
    law_name[57] = "P data pending and room, with Z_FINISH: something is written";
    law_name[32] = "F spoiled check: what is written begins the data";
    law_name[33] = "F spoiled check: no byte of the check used before all the data is written";
    law_name[34] = "F spoiled check: at most four bytes used after the data";
    law_name[35] = "F spoiled check: never the end, a dictionary, or a memory error";
    law_name[36] = "F spoiled check: Z_DATA_ERROR only with the whole check used and all the data written";
    law_name[37] = "F spoiled check: the wrong check all used gives Z_DATA_ERROR";
    law_name[38] = "F the pattern on a spoiled check: lengths and data as the text has them";
    law_name[39] = "F the pattern on a spoiled check: Z_DATA_ERROR with room or no input left, else Z_BUF_ERROR (zlib; the text has it with room, of a whole wrong check and of one cut short, and of too little room)";
    law_name[40] = "F the pattern on a spoiled check, with room: all the data, and the source to the end of the check and no further (zlib; the text has it of a whole wrong check and of one cut short)";
    law_name[41] = "G a dictionary header in hand: Z_NEED_DICT, six used, nothing written, the identifier";
    law_name[42] = "G two bytes that are no header in hand: Z_DATA_ERROR, two used, nothing written";
    law_name[43] = "G part of a header: all of it used, nothing written; Z_OK, or Z_BUF_ERROR with Z_FINISH or nothing given";
    law_name[44] = "G the pairs counted: 65,470 no header, 34 with a dictionary, 32 plain";
    law_name[48] = "F the rest of the data in hand, with room for it: all the data written, and every byte of the check that was given used";
    law_name[49] = "F a check cut short in hand, the data in hand, room: all given used, all the data written; Z_BUF_ERROR with Z_FINISH or no progress, else Z_OK";
    law_name[50] = "H two bytes or more in hand: the first two are used when the call returns";
    law_name[51] = "H a plain header alone: both bytes used, nothing written, then nothing done; uncompress2 says Z_DATA_ERROR, two used";
    law_name[52] = "J a short source: uncompress2 says Z_DATA_ERROR, all of it used, nothing written";
    law_name[53] = "K input left at a call that goes on: no room left; a byte in hand, or no stream, or the next byte of input comes out as it is";
    law_name[54] = "K the byte in hand is the next byte of the data";
    law_name[55] = "L a zlib stream cut short, through uncompress2: Z_BUF_ERROR only with less room than the stream's data";
    law_name[56] = "L a zlib stream cut short, through uncompress2: Z_BUF_ERROR only with less room than the source in hand gives (zlib; the text has it of the streams that begin with the bytes used)";
    law_name[47] = "F a whole wrong check in hand, with room for the data: Z_DATA_ERROR, all the data written, the check used and no more";
    law_name[46] = "  every cutting and every loop ends within its bound";
    tried[46] = 1;
    { z_stream z; int r; memset(&z, 0, sizeof z); asks = 0; frees = 0; fail_at = 1; z.zalloc = za; z.zfree = zf;
      r = inflateInit2(&z, wbits); cur = "init";
      say(26, r == Z_MEM_ERROR && asks == 1 && frees == 0 && z.state == Z_NULL, "inflateInit2 returned %ld, asked %ld, freed %ld", r, asks, frees); }
    if (wbits > 0) { headers(); short_sources(); }
    in = malloc(INMAX); refout = malloc(OUTMAX + 64); out = malloc(OUTMAX + 64);
    while (fgets(line, sizeof line, stdin)) {
        char *p = line; int k = 0;
        while (*p && *p != ' ' && *p != '\n' && k < 255) name[k++] = *p++;
        name[k] = 0; cur = name; n = 0;
        while (*p == ' ') p++;
        if (*p != '-') while (p[0] && p[1] && p[0] != '\n') { unsigned v; if (sscanf(p, "%2x", &v) != 1) break; in[n++] = (unsigned char)v; p += 2; }
        streams++;
        reference();
        for (i = 0; i < 16; i++) cutting(i % 3);
        for (i = 0; i < 8; i++) refusal();
        patterns();
        spoiled();
        cut_sources();
    }
    printf("windowBits %d: %lu streams\n", wbits, streams);
    for (i = 0; i < NLAW; i++) if (law_name[i])
        printf("%s %-72s tried %8lu\n", broke[i] ? "BROKE" : "holds", law_name[i], tried[i]), (void)(broke[i] && printf("      broke %lu times\n", broke[i]));
    printf("for information: raw stream whole and output pending %lu times; bytes written at a refusal %lu times; the pattern says data error of a valid raw stream %lu times\n",
           info_pending, info_wrote_at_refusal, info_pattern_wrong_for_raw);
    if (wbits > 0) printf("for information: sources cut short through uncompress2: %lu calls; Z_BUF_ERROR %lu times, %lu of them with room one short of the stream's data; Z_DATA_ERROR %lu times\n",
           info_cut_calls, info_cut_buf, info_cut_full, info_cut_data);
    printf("for information: input left at a call that went on: a byte in hand %lu times; the next byte of input to be written %lu times; no stream %lu times\n",
           info_ready, info_next_input, info_no_stream);
    for (i = 0; i < NLAW; i++) if (broke[i]) return 1;
    {
        /* A law that was never tried shows nothing.  These are of zlib
           streams alone and are not tried on raw ones. */
        static const int zlib_only[] = {1, 10, 15, 16, 17, 18, 20, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 55, 56};
        int j, untried = 0;
        for (i = 0; i < NLAW; i++) {
            int skip = 0;
            if (!law_name[i] || tried[i]) continue;
            for (j = 0; j < (int)(sizeof zlib_only / sizeof zlib_only[0]); j++) if (wbits < 0 && zlib_only[j] == i) skip = 1;
            if (!skip) { printf("NOT TRIED %s\n", law_name[i]); untried = 1; }
        }
        if (untried) return 1;
    }
    return 0;
}
