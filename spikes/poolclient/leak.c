/* WRONG, on purpose.  The client of client.c without its call of
   inflateEnd: it reports with zlib's state still allocated.  `make
   leak` shows that the proof of main then fails.  The rest of this
   comment is client.c's.

   A client of zlib that hands its result out, with an allocator that
   is part of the program.

   zlib's inflate.c and zutil.c are in the program as zlib ships them.
   zutil.c's zcalloc and zcfree call malloc and free, and the program
   defines those two itself, as calls of the pool (poolstd.h, pool.h:
   ours, not zlib's).  No line of zlib is changed and no flag renames
   anything.

   main inflates one stored block of two bytes and calls report with
   the answer of the last call made, the output and its length.  If
   inflateInit2 cannot get memory it calls report with that answer and
   a length of 0.  report is outside the program.

   This is a harness for proofs about CompCert's reading of the
   program.  It is not ISO C: see pool.h and poolstd.h. */
#include "inflate.c"
#include "poolstd.h"
#include "zutil.c"

extern void report(int status, const unsigned char *p, unsigned long n);

int main(void) {
    unsigned char in[7];
    unsigned char out[2];
    z_stream strm;
    int ret;

    in[0] = 1; in[1] = 2; in[2] = 0; in[3] = 253; in[4] = 255;
    in[5] = 72; in[6] = 105;

    strm.zalloc = Z_NULL;
    strm.zfree = Z_NULL;
    strm.opaque = Z_NULL;
    strm.next_in = in;
    strm.avail_in = 7;
    ret = inflateInit2(&strm, -15);
    if (ret != Z_OK) {
        report(ret, out, 0);
        return ret;
    }
    strm.next_out = out;
    strm.avail_out = 2;
    ret = inflate(&strm, Z_FINISH);
    /* WRONG, on purpose: inflateEnd is not called. */
    report(ret, out, 2);
    return ret;
}
