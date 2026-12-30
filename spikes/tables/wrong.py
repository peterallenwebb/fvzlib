#!/usr/bin/env python3
"""Make wrong versions of this spike's files, and check that each fails.

A wrong version is one change to one file.  It is made in a directory of
its own under wrong/, beside copies of the other files as they were
built.  The changed file has to fail to compile, inside the proof named
here and with the error named here.  So a version that fails for another
reason, such as a change that does not parse, is not counted as refused.

Where the change is to a definition and the proof is in another file,
the version names that file as well.  Then the changed file has to
compile, and the file with the proof has to fail.  Where other files
stand between the two, the version names them too, in order, and each
is compiled again and has to compile: so the file with the proof fails
on the change, and not on a compiled file that is out of date.

The script's working is that of spikes/wholecall's, but for two things:
a text to change may be given with the number of times it stands in the
file, where a statement is said twice; and the versions are tried six
at a time.  The versions are this spike's.

Usage: wrong.py --flags "ROCQ FLAGS" [--only NAME]
       Run in the spike's directory, after its files are built.
"""
import argparse
import concurrent.futures
import pathlib
import re
import shlex
import shutil
import subprocess
import sys

# name: (file changed, text before, text after, the proof it must fail
# in, a part of the error it must give), or with a sixth part, the file
# that proof is in, or with a seventh, the files between the two.  The
# text before may be a pair: the text, and how many times it stands.
VERSIONS = {
    # ---- The model made wrong, in Table.v.  Each stops a proof about the
    # model.  Each is also built as a program by programs.py,
    # and the test has to tell it from zlib.
    'model-a-subtable-one-bit-larger': (
        'Table',
        "if left' <=? 0 then curr",
        "if left' <? 0 then curr",
        'grow_enough',
        'Cannot find witness',
        'Order',
        ('Lemmas', 'Accepts', 'Single', 'InOrder', 'Walk', 'Filled', 'Tile',
         'Agrees', 'Decodes')),
    'model-the-drop-never-set': (
        'Table',
        'let drop1 := if (drop s =? 0)%nat then root else drop s in',
        'let drop1 := drop s in',
        'make_unfold',
        'Unable to unify',
        'General',
        ('Lemmas', 'Accepts', 'Single', 'InOrder', 'Walk', 'Filled', 'Tile',
         'Agrees', 'Decodes', 'Order', 'Multi')),
    'model-no-marker-for-an-incomplete-code': (
        'Table',
        'Built (if huff1 =? 0 then t1\n',
        'Built (if huff1 =? huff1 then t1\n',
        'make_last',
        'Unable to unify',
        'Single',
        ('Lemmas', 'Accepts')),
    'model-the-root-not-raised-to-the-shortest': (
        'Table',
        'let root := Nat.max root0 min in',
        'let root := root0 in',
        'table_is_walk',
        'Found no subterm matching',
        'InOrder',
        ('Lemmas', 'Accepts', 'Single')),
    'model-the-root-not-lowered-to-the-longest': (
        'Table',
        'let root0 := Nat.min bits max in',
        'let root0 := bits in',
        'table_is_walk',
        'Found no subterm matching',
        'InOrder',
        ('Lemmas', 'Accepts', 'Single')),
    'model-room-never-checked': (
        'Table',
        '| LENS => ENOUGH_LENS <? used',
        '| LENS => false',
        'too_much_small',
        'Unable to unify',
        'InOrder',
        ('Lemmas', 'Accepts', 'Single')),
    'model-end-of-block-as-a-literal': (
        'Table',
        'if (w + 1 <? match_of ty)%nat then (0, bits, Z.of_nat w)',
        'if (w <? match_of ty)%nat then (0, bits, Z.of_nat w)',
        'entry_shape',
        'Wrong bullet',
        'Decodes',
        ('Lemmas', 'Accepts', 'Single', 'InOrder', 'Walk', 'Filled', 'Tile',
         'Agrees')),
    'model-an-incomplete-code-of-lengths-taken': (
        'Table',
        '|| negb (max =? 1)%nat)',
        '&& negb (max =? 1)%nat)',
        'too_few_refused',
        'Found no subterm matching',
        'Accepts',
        ()),
    'model-over-subscribed-taken': (
        'Table',
        "if left' <? 0 then None else left_from",
        "if left' <? -1 then None else left_from",
        'left_some',
        'No primitive equality found',
        'Accepts',
        ()),
    'model-codes-counted-forward': (
        'Table',
        'else Z.land huff (2 ^ Z.of_nat j - 1) + 2 ^ Z.of_nat j',
        'else huff + 1',
        'back_increment_low',
        'Found no subterm matching',
        'Lemmas',
        ()),
    'model-the-link-says-the-old-table': (
        'Table',
        '(Some (Z.of_nat curr1, Z.of_nat root, next1))',
        '(Some (Z.of_nat curr1, Z.of_nat root, next s))',
        'make_unfold',
        'Unable to unify',
        'General',
        ('Lemmas', 'Accepts', 'Single', 'InOrder', 'Walk', 'Filled', 'Tile',
         'Agrees', 'Decodes', 'Order', 'Multi')),
    'model-the-link-with-the-code-bits': (
        'Table',
        '(Some (Z.of_nat curr1, Z.of_nat root, next1))',
        '(Some (Z.of_nat curr1, Z.of_nat (len1 - drop1), next1))',
        'make_unfold',
        'Unable to unify',
        'General',
        ('Lemmas', 'Accepts', 'Single', 'InOrder', 'Walk', 'Filled', 'Tile',
         'Agrees', 'Decodes', 'Order', 'Multi')),
    'model-sorted-by-symbol-alone': (
        'Table',
        '(seq 1 MAXBITS).\n\n(** A table as it is filled',
        '(rev (seq 1 MAXBITS)).\n\n(** A table as it is filled',
        'sorted_is',
        'Unable to unify',
        'InOrder',
        ('Lemmas', 'Accepts', 'Single')),
    'model-no-codes-gives-one-entry': (
        'Table',
        'Built [Some (64, 1, 0); Some (64, 1, 0)] 1',
        'Built [Some (64, 1, 0)] 1',
        'no_codes_table',
        'Unable to unify',
        'Accepts',
        ()),
    'model-the-length-not-reread': (
        'Table',
        'else go (nth (nth sym1 work 0%nat) lens 0%nat)',
        'else go (S (len s))',
        'make_next',
        'Found no subterm matching',
        'Single',
        ('Lemmas', 'Accepts')),
    'model-one-entry-fewer-written': (
        'Table',
        'let t1 := fill (2 ^ (curr s - (len s - drop s)))',
        'let t1 := fill (2 ^ (curr s - (len s - drop s)) - 1)',
        'make_last',
        'Unable to unify',
        'Single',
        ('Lemmas', 'Accepts')),
    'model-entries-one-place-on': (
        'Table',
        '(next s + Z.shiftr (huff s) (Z.of_nat (drop s))) incr here',
        '(next s + 1 + Z.shiftr (huff s) (Z.of_nat (drop s))) incr here',
        'make_last',
        'Unable to unify',
        'Single',
        ('Lemmas', 'Accepts')),
    'model-the-entry-with-one-bit-more': (
        'Table',
        ('let here := entry_for ty (nth (sym s) work 0%nat)\n'
         '                    (Z.of_nat (len s - drop s)) in'),
        ('let here := entry_for ty (nth (sym s) work 0%nat)\n'
         '                    (Z.of_nat (len s - drop s) + 1) in'),
        'make_last',
        'Unable to unify',
        'Single',
        ('Lemmas', 'Accepts')),
    'model-the-next-symbols-entry': (
        'Table',
        'let here := entry_for ty (nth (sym s) work 0%nat)',
        'let here := entry_for ty (nth (S (sym s)) work 0%nat)',
        'make_last',
        'Unable to unify',
        'Single',
        ('Lemmas', 'Accepts')),
    # zlib's two limits, each one less: the room is then not proven enough.
    # FinalExamples.v stops on these as well, by computation; Enough.v is
    # the file named, because it holds the theorem.
    'model-the-room-for-lengths-one-less': (
        'Table',
        'Definition ENOUGH_LENS : Z := 852.',
        'Definition ENOUGH_LENS : Z := 851.',
        'lens_enough',
        'Cannot find witness',
        'Enough',
        ('Lemmas', 'Accepts', 'Single', 'InOrder', 'Walk', 'Filled', 'Tile',
         'Agrees', 'Decodes', 'Order', 'Multi', 'General', 'Final', 'One',
         'Total', 'Exact', 'Count', 'Opens', 'Lengths')),
    'model-the-room-for-distances-one-less': (
        'Table',
        'Definition ENOUGH_DISTS : Z := 592.',
        'Definition ENOUGH_DISTS : Z := 591.',
        'dists_enough',
        'Cannot find witness',
        'Enough',
        ('Lemmas', 'Accepts', 'Single', 'InOrder', 'Walk', 'Filled', 'Tile',
         'Agrees', 'Decodes', 'Order', 'Multi', 'General', 'Final', 'One',
         'Total', 'Exact', 'Count', 'Opens', 'Lengths')),
    # The room for distances taken as the room for lengths.  No theorem
    # on the room stops, since the room is then larger; the example of
    # a distance code that needs 594 entries does.
    'model-the-room-for-distances-that-for-lengths': (
        'Table',
        '  | DISTS => ENOUGH_DISTS <? used',
        '  | DISTS => ENOUGH_LENS <? used',
        'needs_594',
        'Unable to unify "Not_enough"',
        'FinalExamples',
        ('Lemmas', 'Accepts', 'Single', 'InOrder', 'Walk', 'Filled', 'Tile',
         'Agrees', 'Decodes', 'Order', 'Multi', 'General', 'Final')),
    # ---- What Safe.v says the loop needs at each pass, made wrong.
    'safe-curr-14-at-most': (
        'Safe',
        '  /\\ (curr s <= 15)%nat\n',
        '  /\\ (curr s <= 14)%nat\n',
        'step_ok_here',
        'The term "P3" has type'),
    'safe-two-codes-left-at-least': (
        'Safe',
        '  /\\ (1 <= nth (len s) (count s) 0)%nat\n',
        '  /\\ (2 <= nth (len s) (count s) 0)%nat\n',
        'step_ok_here',
        'The term "C" has type'),
    'safe-a-place-to-spare': (
        'Safe',
        '       - 2 ^ Z.of_nat (len s - drop s) < Z.of_nat (length (tbl s)).',
        '       - 2 ^ Z.of_nat (len s - drop s) < Z.of_nat (length (tbl s)) - 1.',
        'step_ok_here',
        'Cannot find witness'),
    'safe-the-entry-never-fills-the-table': (
        'Safe',
        '  /\\ (len s - drop s <= curr s)%nat\n',
        '  /\\ (len s - drop s < curr s)%nat\n',
        'step_ok_here',
        'The term "P2" has type'),
    'safe-one-more-length-symbol': (
        'Safe',
        'match ty with CODES => 19 | LENS => 288 | DISTS => 32 end%nat.',
        'match ty with CODES => 19 | LENS => 289 | DISTS => 32 end%nat.',
        'within_tables',
        'Cannot find witness'),
    'safe-two-more-code-length-symbols': (
        'Safe',
        'match ty with CODES => 19 | LENS => 288 | DISTS => 32 end%nat.',
        'match ty with CODES => 21 | LENS => 288 | DISTS => 32 end%nat.',
        'within_tables',
        'Cannot find witness'),
    'safe-the-link-never-at-nought': (
        'Safe',
        '          0 <= low1 < Z.of_nat (length t1)\n',
        '          0 < low1 < Z.of_nat (length t1)\n',
        'safe_general',
        'Cannot find witness'),
    'safe-the-new-table-of-14-bits': (
        'Safe',
        '    (drop1 <= len1)%nat /\\ (curr1 <= 15)%nat\n',
        '    (drop1 <= len1)%nat /\\ (curr1 <= 14)%nat\n',
        'safe_general',
        'The term "G15" has type'),
    'safe-the-table-one-longer-than-used': (
        'Safe',
        '  Z.of_nat (length (tbl s)) = used s\n',
        '  Z.of_nat (length (tbl s)) = used s + 1\n',
        'step_ok_here',
        'The term "Lt" has type'),
    'safe-the-drop-below-the-length': (
        'Safe',
        '  /\\ (drop s <= len s)%nat\n',
        '  /\\ (drop s < len s)%nat\n',
        'step_ok_here',
        'The term "P1" has type'),
    # Said twice, in [safe] and in the lemma that unfolds it: both are
    # changed, or the lemma alone would stop.
    'safe-no-entry-after-the-loop': (
        'Safe',
        ('huff1 = 0 \\/ 0 <= next s + huff1 < Z.of_nat (length t1)\n', 2),
        'huff1 = 0\n',
        'safe_general',
        'Not an inductive goal'),
    # ---- The statements of Written.v, made wrong.
    'written-one-entry-past-the-first-table': (
        'Written',
        ('Theorem first_table_written i : (i < 2 ^ root)%nat -> nth i t None <> '
         'None.'),
        ('Theorem first_table_written i : (i <= 2 ^ root)%nat -> nth i t None <> '
         'None.'),
        'first_table_written',
        'Cannot find witness'),
    'written-one-entry-past-a-second-table': (
        'Written',
        '  0 <= j < 2 ^ op ->\n  nth (Z.to_nat (off + j)) t None <> None.',
        '  0 <= j <= 2 ^ op ->\n  nth (Z.to_nat (off + j)) t None <> None.',
        'second_tables_written',
        'Cannot find witness'),
    'written-a-link-says-one-bit-more': (
        'Written',
        ('  negb (op =? 0) && (Z.land op 240 =? 0) = true ->\n'
         '  bts = Z.of_nat root.'),
        ('  negb (op =? 0) && (Z.land op 240 =? 0) = true ->\n'
         '  bts = Z.of_nat root + 1.'),
        'links_say_root',
        'Cannot solve this goal'),
    'written-every-entry-says-root': (
        'Written',
        ('  nth i t None = Some (op, bts, off) ->\n'
         '  negb (op =? 0) && (Z.land op 240 =? 0) = true ->\n'
         '  bts = Z.of_nat root.'),
        '  nth i t None = Some (op, bts, off) ->\n  bts = Z.of_nat root.',
        'links_say_root',
        'No product even after head-reduction'),
    # ---- Sort.v made wrong: three in the two loops, one in the test for a
    # symbol with no code, two in the statements.
    'sort-the-offset-not-moved-on': (
        'Sort',
        "else place (S sym) rest' (set_at l (S (nth l offs 0)) offs)",
        "else place (S sym) rest' offs",
        'place_inv',
        'The term "J1" has type'),
    'sort-the-offsets-begin-at-one': (
        'Sort',
        ('Definition offsets (count : list nat) : list nat := 0 :: run count 1 '
         '15 0.'),
        ('Definition offsets (count : list nat) : list nat := 0 :: run count 1 '
         '15 1.'),
        'nth_offsets',
        'Unable to unify'),
    'sort-the-offset-of-the-length-before': (
        'Sort',
        "  | S n' => o :: run count (S l) n' (o + nth l count 0)",
        "  | S n' => o :: run count (S l) n' (o + nth (l - 1) count 0)",
        'run_nth',
        'Cannot find witness'),
    'sort-one-place-more-is-sorted': (
        'Sort',
        '  firstn (length (sorted lens)) (sort_symbols lens work) = sorted lens\n',
        ('  firstn (S (length (sorted lens))) (sort_symbols lens work) = sorted '
         'lens\n'),
        'sort_symbols_is',
        'Found no subterm matching'),
    'sort-symbols-with-no-code-placed': (
        'Sort',
        "      if l =? 0 then place (S sym) rest' offs work\n      else place",
        "      if l =? 16 then place (S sym) rest' offs work\n      else place",
        'place_inv',
        'Unable to unify'),
    'sort-a-place-to-spare-in-work': (
        'Sort',
        '  placed_within (length (sorted lens)) lens (offsets (counts lens)).',
        '  placed_within (length (sorted lens) - 1) lens (offsets (counts lens)).',
        'sort_writes_within',
        'Unable to unify'),
    # ---- The room.  The search made wrong, the count made wrong, the
    # statements made wrong.
    'room-search-leaves-out-the-most': (
        'Room',
        '  if K =? 1 then left else (left * K - n) / (K - 1).',
        '  if K =? 1 then left else (left * K - n) / (K - 1) - 1.',
        'tried',
        'Unable to unify'),
    'room-search-leaves-out-the-fewest': (
        'Room',
        'Definition least (n left : Z) : Z := Z.max (2 * left - n) 0.',
        'Definition least (n left : Z) : Z := Z.max (2 * left - n + 1) 0.',
        'tried',
        'Cannot find witness'),
    'room-count-without-what-is-carried': (
        'Room',
        '            + (if (left - use) mod S =? 0 then 0 else 1)).',
        '            + 0).',
        'room_lens',
        'Unable to unify'),
    'room-one-entry-less': (
        'Room',
        ('length cs = 15%nat -> completes cs n 2 -> n <= 286 -> reckon 9 cs <= '
         '852.'),
        ('length cs = 15%nat -> completes cs n 2 -> n <= 286 -> reckon 9 cs <= '
         '851.'),
        'lens_room',
        'The term "room_lens" has type'),
    'room-one-symbol-more-in-the-search': (
        'Room',
        'length cs = 15%nat -> completes cs n 2 -> n <= 30 -> reckon 6 cs <= 592.',
        'length cs = 15%nat -> completes cs n 2 -> n <= 31 -> reckon 6 cs <= 592.',
        'dists_room',
        'The term "N" has type'),
    'room-sub-table-one-bit-larger': (
        'Exact',
        '  = deep (lowof b) (b :: rest) - root.\nProof.',
        '  = S (deep (lowof b) (b :: rest)) - root.\nProof.',
        'grow_exact',
        'Cannot find witness'),
    'room-sub-tables-counted-at-half': (
        'Count',
        ('      then 2 ^ Z.of_nat (deep (lowof b) (b :: rest) - root) + opens '
         '(lowof b) rest'),
        ('      then 2 ^ Z.of_nat (deep (lowof b) (b :: rest) - root - 1) + '
         'opens (lowof b) rest'),
        'make_count',
        'Cannot find witness'),
    'room-not-enough-with-room-to-spare': (
        'Count',
        '  | Not_enough => too_much ty (u + opens lw rest) = true',
        '  | Not_enough => too_much ty (u + opens lw rest + 1) = false',
        'make_count',
        'Unable to unify'),
    'room-the-count-at-another-root': (
        'Lengths',
        '  = Room.reckon_from (Z.of_nat root) 1 2 (cs_from 1 15).\nProof.',
        '  = Room.reckon_from (Z.of_nat (S root)) 1 2 (cs_from 1 15).\nProof.',
        'closes_reckon',
        'Cannot find witness'),
    'room-more-symbols-than-codes': (
        'Lengths',
        '  total (cs_from lens l0 m) <= Z.of_nat (length lens).',
        '  total (cs_from lens l0 m) < Z.of_nat (length lens).',
        'total_counts',
        'Cannot find witness'),
    'room-one-length-symbol-more': (
        'Enough',
        'Theorem lens_enough lens :\n'
        '  full 15 lens -> (length lens <= 286)%nat ->',
        'Theorem lens_enough lens :\n'
        '  full 15 lens -> (length lens <= 287)%nat ->',
        'lens_enough',
        'Cannot find witness'),
    'room-one-distance-symbol-more': (
        'Enough',
        'Theorem dists_enough lens :\n'
        '  full 15 lens -> (length lens <= 30)%nat ->',
        'Theorem dists_enough lens :\n'
        '  full 15 lens -> (length lens <= 31)%nat ->',
        'dists_enough',
        'Cannot find witness'),
    'room-a-root-of-ten-bits': (
        'Enough',
        ('  inflate_table LENS lens 9 <> Not_enough.\n'
         'Proof.\n'
         '  intros Fu Hn NE.\n'
         '  destruct (not_enough_count LENS lens 9 Fu NE)'),
        ('  inflate_table LENS lens 10 <> Not_enough.\n'
         'Proof.\n'
         '  intros Fu Hn NE.\n'
         '  destruct (not_enough_count LENS lens 10 Fu NE)'),
        'lens_enough',
        'Cannot find witness'),
    # ---- What is returned, the lists refused, and the fixed table as
    # the generator writes it, made wrong.  Added with the three files of
    # the collaborator's review of 2026-12-30.
    'returned-one-entry-less': (
        'Returned',
        '(length lt <= 852 /\\ length dt <= 592 /\\ length (lt ++ dt) <= 1444)%nat.',
        '(length lt <= 851 /\\ length dt <= 592 /\\ length (lt ++ dt) <= 1444)%nat.',
        'combined_size',
        'Cannot find witness'),
    'returned-both-one-entry-less': (
        'Returned',
        '(length lt <= 852 /\\ length dt <= 592 /\\ length (lt ++ dt) <= 1444)%nat.',
        '(length lt <= 852 /\\ length dt <= 592 /\\ length (lt ++ dt) <= 1443)%nat.',
        'combined_size',
        'Cannot find witness'),
    'refused-a-complete-code-too': (
        'Refused',
        '   exists lft, Table.left_from count 1 15 1 = Some lft /\\ 0 < lft /\\',
        '   exists lft, Table.left_from count 1 15 1 = Some lft /\\ 0 <= lft /\\',
        'refusal_exact',
        'Unable to unify'),
    'refused-no-codes-too': (
        'Refused',
        '  max <> 0%nat /\\\n',
        '  True /\\\n',
        'refusal_exact',
        'No such contradiction'),
    'review-the-fixed-table-unchanged': (
        'Review',
        '      Some ((if Nat.eqb (Nat.land i 127) 99 then 64%Z else op), b, v)',
        '      Some (op, b, v)',
        'generated_lenfix_exact',
        'Unable to unify'),
    'review-another-symbol-for-the-end-of-block': (
        'Review',
        '  nth 256 lens 0 <> 0 ->\n  (inflate_table LENS lens bits = Invalid <->',
        '  nth 255 lens 0 <> 0 ->\n  (inflate_table LENS lens bits = Invalid <->',
        'literal_invalid_after_eob_guard',
        'Cannot solve this goal'),
}

PROOF = re.compile(r"^\s*(?:Lemma|Theorem|Corollary|Example|Definition|Fixpoint)\s+"
                   r"([\w']+)")
AT = re.compile(r'File "\./(\w+)\.v", line (\d+)')


def deeper(flags):
    """The flags, for a directory two levels further down."""
    out = []
    for f in flags:
        out.append("../../" + f if f.startswith("../") else f)
    return out


def one(name, version, flags):
    changed, before, after, proof, expect = version[:5]
    fails = version[5] if len(version) > 5 else changed
    between = version[6] if len(version) > 6 else ()
    times = 1
    if isinstance(before, tuple):
        before, times = before
    here = pathlib.Path(".")
    where = here / "wrong" / name
    if where.exists():
        shutil.rmtree(where)
    where.mkdir(parents=True)
    for path in list(here.glob("*.v")) + list(here.glob("*.vo")):
        if path.name not in ("AxiomAudit.v", "Extract.v"):
            shutil.copy(path, where / path.name)
    text = (where / (changed + ".v")).read_text()
    if text.count(before) != times:
        return (f"wrong: ERROR {name}: the text to change is not found "
                f"{'once' if times == 1 else str(times) + ' times'}")
    text = text.replace(before, after)
    (where / (changed + ".v")).write_text(text)
    if fails != changed:
        for unit in (changed,) + tuple(between):
            done = subprocess.run(["rocq", "compile"] + deeper(flags)
                                  + [unit + ".v"], cwd=where,
                                  capture_output=True, text=True)
            if done.returncode != 0:
                tail = " / ".join((done.stdout + done.stderr).strip()
                                  .splitlines()[-3:])
                return (f"wrong: ERROR {name}: {unit}.v itself does not "
                        f"compile: {tail}")
        text = (where / (fails + ".v")).read_text()
    done = subprocess.run(["rocq", "compile"] + deeper(flags)
                          + [fails + ".v"], cwd=where,
                          capture_output=True, text=True)
    out = done.stdout + done.stderr
    if done.returncode == 0:
        return f"wrong: ERROR {name}: {fails}.v compiled"
    at = AT.findall(out)
    inside = "nowhere"
    if at and at[-1][0] == fails:
        for line in text.splitlines()[:int(at[-1][1])]:
            m = PROOF.match(line)
            if m:
                inside = m.group(1)
    if inside != proof or expect not in out:
        tail = " / ".join(out.strip().splitlines()[-3:])
        return (f"wrong: ERROR {name}: {fails}.v failed otherwise than "
                f"expected, in `{inside}`: {tail}")
    shutil.rmtree(where)
    return f"wrong: {name} fails in {fails}.v in `{proof}`, as it should"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--flags", default="")
    parser.add_argument("--only", help="one version, by name")
    args = parser.parse_args()
    flags = shlex.split(args.flags)
    versions = VERSIONS
    if args.only:
        if args.only not in versions:
            print(f"wrong: ERROR no version `{args.only}`")
            return 1
        versions = {args.only: versions[args.only]}
    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        lines = list(pool.map(lambda item: one(item[0], item[1], flags),
                              versions.items()))
    for line in lines:
        print(line, flush=True)
    bad = [line for line in lines if "ERROR" in line]
    if not bad:
        print(f"wrong: all {len(lines)} wrong versions fail, as they should")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
