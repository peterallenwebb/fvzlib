/* Two callers that give inflate its input in pieces.

   inflate.c is read as zlib compiles it, and two functions are put
   after it.

   feed2 gives inflate a first piece, in one buffer, with the room for
   output that the stream came with.  It then writes over the start of
   that buffer, gives inflate a second piece in another buffer, with
   other room for output, and returns what the second call answers.
   So the second call has an input buffer and an output buffer of its
   own. */
#include "inflate.c"

int feed2(z_streamp strm, unsigned char *a, unsigned na,
          unsigned char *b, unsigned nb,
          unsigned char *out2, unsigned m2) {
    int ret;
    strm->next_in = a;
    strm->avail_in = na;
    ret = inflate(strm, Z_NO_FLUSH);
    if (ret != Z_OK)
        return ret;
    a[0] = 0;
    strm->next_in = b;
    strm->avail_in = nb;
    strm->next_out = out2;
    strm->avail_out = m2;
    return inflate(strm, Z_NO_FLUSH);
}

/* A caller that gives inflate its input a byte at a time.  Every byte
   is put in the same buffer of one byte, so each call's input is
   written over before the next call. */
int feed_each(z_streamp strm, const unsigned char *src, unsigned n,
              unsigned char *one) {
    unsigned i;
    int ret;
    for (i = 0; i < n; i++) {
        one[0] = src[i];
        strm->next_in = one;
        strm->avail_in = 1;
        ret = inflate(strm, Z_NO_FLUSH);
        if (ret != Z_OK)
            return ret;
    }
    return Z_OK;
}
