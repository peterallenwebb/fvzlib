"""The two clients, changed so that each expects something that is not so.

Each is one change to a client's C.  run.py checks what the changed
client returns when it is compiled and run against zlib, and wrong.py
checks that the proof of its main fails.

name: (the client, the text before, the text after, what the changed
client returns when run, or None where it must not be run).
"""

C_VERSIONS = {
    # ---- readone.c
    'one-expects-a-refusal': (
        'readone', 'if (ret != 0) return 1;', 'if (ret != -1) return 1;', 1),
    'one-expects-the-root-it-asked-for': (
        'readone', 'if (bits != 1) return 2;', 'if (bits != 6) return 2;', 2),
    'one-expects-the-pointer-an-entry-further': (
        'readone', 'if (next != table + 2) return 3;',
        'if (next != table + 3) return 3;', 3),
    'one-expects-another-value-in-the-second-entry': (
        'readone', 'if (table[1].val != 2) return 9;',
        'if (table[1].val != 3) return 9;', 9),
    # ---- readtwo.c
    'two-expects-the-second-table-an-entry-later': (
        'readtwo', 'if (distcode != table + 514) return 5;',
        'if (distcode != table + 515) return 5;', 5),
    'two-expects-the-link-to-lead-an-entry-early': (
        'readtwo', 'if (lencode[511].val != 512) return 9;',
        'if (lencode[511].val != 511) return 9;', 9),
    'two-expects-another-symbol-through-the-link': (
        'readtwo', 'if (lencode[lencode[511].val + 1].val != 10) return 15;',
        'if (lencode[lencode[511].val + 1].val != 9) return 15;', 15),
    'two-expects-the-distance-root-it-asked-for': (
        'readtwo', 'if (distbits != 1) return 4;',
        'if (distbits != 6) return 4;', 4),
    # A read past the end of the array.  It is not run.
    'two-reads-past-the-array': (
        'readtwo', 'if (distcode[1].val != 2) return 21;',
        'if (distcode[930].val != 2) return 21;', None),
}
