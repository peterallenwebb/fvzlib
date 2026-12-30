/* Run pristine zlib's inflate_table on lines `NAME TYPE BITS L0,L1,...`.

   tables table   prints `NAME RET BITS USED E0 E1 ...`, each E as
                  OP:BITS:VAL, or - for a place of the table that the
                  call did not write; or `NAME RET` where the call does
                  not return 0
   tables work    prints `NAME RET W0,W1,...`: the work area after the
                  call, which held 65535 in each of its places before
                  it.  A call that returns -1 never reaches the sorting,
                  and prints `NAME -1`.

   This calls inflate_table itself, as inflate does, with the lists that
   the test makes.  The table is given room for 1 << 17 entries. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "zutil.h"
#include "inftrees.h"

#define ROOM (1 << 17)
static code room[ROOM];
static char line[1 << 16];

int main(int argc, char **argv) {
    int want_work = argc > 1 && !strcmp(argv[1], "work");
    while (fgets(line, sizeof line, stdin)) {
        char name[256], type[16], *p;
        unsigned bits, n = 0, i;
        unsigned short lens[512], work[512];
        int at = 0, ret;
        codetype t;
        code *next = room;
        if (sscanf(line, "%255s %15s %u %n", name, type, &bits, &at) != 3)
            continue;
        p = line + at;
        while (*p && *p != '\n' && n < 512) {
            lens[n++] = (unsigned short)strtoul(p, &p, 10);
            if (*p == ',') p++;
        }
        t = !strcmp(type, "codes") ? CODES : !strcmp(type, "lens") ? LENS : DISTS;
        for (i = 0; i < ROOM; i++) {
            room[i].op = 255; room[i].bits = 255; room[i].val = 65535;
        }
        for (i = 0; i < 512; i++) work[i] = 65535;
        ret = inflate_table(t, lens, n, &next, &bits, work);
        if (want_work) {
            if (ret == -1) { printf("%s -1\n", name); continue; }
            printf("%s %d ", name, ret);
            for (i = 0; i < n; i++) printf("%s%u", i ? "," : "", work[i]);
            printf("\n");
            continue;
        }
        if (ret != 0) { printf("%s %d\n", name, ret); continue; }
        {
            unsigned used = (unsigned)(next - room);
            printf("%s 0 %u %u", name, bits, used);
            for (i = 0; i < used; i++) {
                if (room[i].op == 255 && room[i].bits == 255 && room[i].val == 65535)
                    printf(" -");
                else
                    printf(" %u:%u:%u", room[i].op, room[i].bits, room[i].val);
            }
            printf("\n");
        }
    }
    return 0;
}
