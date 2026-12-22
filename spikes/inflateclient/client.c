/* A whole program around inflate.

   inflate.c is read as zlib compiles it, and a main is put after it.
   The main makes a stream and a state by hand, in the state the
   stored-block contract asks for, gives it one stored block of two
   bytes, and calls inflate once.  It does not call inflateInit: no
   contract is proven for that function.

   The two functions given to the stream for memory are never called on
   this path, and their contracts say so. */
#include "inflate.c"

static voidpf no_alloc(voidpf opaque, uInt items, uInt size) {
    return 0;
}

static void no_free(voidpf opaque, voidpf address) {
}

int main(void) {
    unsigned char in[7];
    unsigned char out[2];
    z_stream strm;
    struct inflate_state st;
    int ret;
    in[0] = 1; in[1] = 2; in[2] = 0; in[3] = 253; in[4] = 255;
    in[5] = 72; in[6] = 105;
    strm.next_in = in;
    strm.avail_in = 7;
    strm.total_in = 0;
    strm.next_out = out;
    strm.avail_out = 2;
    strm.total_out = 0;
    strm.state = (struct internal_state *)&st;
    strm.zalloc = no_alloc;
    strm.zfree = no_free;
    st.strm = &strm;
    st.mode = TYPE;
    st.last = 0;
    st.wrap = 0;
    st.total = 0;
    st.wsize = 0;
    st.hold = 0;
    st.bits = 0;
    ret = inflate(&strm, Z_FINISH);
    return ret;
}
