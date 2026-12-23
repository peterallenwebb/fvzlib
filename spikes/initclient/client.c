/* A whole program around inflate, as a user of zlib writes it.

   inflate.c is read as zlib compiles it, and a main is put after it.
   The main asks zlib to make the state, for a raw stream, gives it one
   stored block of two bytes, calls inflate once, and ends the stream.

   The stream's functions for memory are left null, so zlib uses its
   own, zcalloc and zcfree.  If no memory can be had, inflateInit2
   answers Z_MEM_ERROR and the main returns that. */
#include "inflate.c"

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
    ret = inflateInit2(&strm, -15);
    if (ret != Z_OK)
        return ret;
    strm.next_in = in;
    strm.avail_in = 7;
    strm.next_out = out;
    strm.avail_out = 2;
    ret = inflate(&strm, Z_FINISH);
    inflateEnd(&strm);
    return ret;
}
