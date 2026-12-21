/* Smallest examples of constructs that zlib has outside adler32.c. */
typedef unsigned long word;

/* a union written by one member and read by the other, as ct_data */
union both { unsigned short freq; unsigned short code; };
unsigned short other_member(union both *u) { u->freq = 7; return u->code; }
unsigned short same_member(union both *u) { u->freq = 7; return u->freq; }

/* bytes read as a word, as the braided crc32 */
word as_word(const unsigned char *p) { return *(const word *)p; }

/* the first byte of a number, as the test of byte order in crc32 */
int first_byte(void) { unsigned endian = 1; return *(unsigned char *)&endian; }

/* a pointer made into a number and masked, as the alignment in crc32 */
int low_bits(const unsigned char *p) { return ((word)p & 7) != 0; }

/* two pointers compared for order */
int before(const unsigned char *p, const unsigned char *q) { return p < q; }
