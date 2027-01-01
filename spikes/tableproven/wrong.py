#!/usr/bin/env python3
"""Make wrong versions of this spike's files, and check that each fails.

A wrong version is one change to one file.  It is made in a directory of
its own under wrong/, beside copies of the other files as they were
built.  The changed file has to fail to compile, inside the proof named
here and with the error named here.  So a version that fails for another
reason, such as a change that does not parse, is not counted as refused.

Where the change is to a definition and the proof is in another file,
the version names that file as well.  Then the changed file has to
compile, and the file with the proof has to fail.

Most of the versions are of the contract of inflate_table: what it
says the function returns and writes, made wrong, and what it asks of
the caller, taken away.  Each has to stop the proof of the function.
A version that takes longer than LIMIT seconds is not counted as
refused, and neither is one whose other files take longer than that to
compile.

The script's working is that of spikes/tables's, but for that limit and
for how many are tried at once.

Usage: wrong.py --flags "ROCQ FLAGS" [--jobs N] [--only NAME]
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

# No version may take longer than this to fail, in seconds.
LIMIT = 1500

RETURNS = ('| Table.Built _ _ => 0 | Table.Invalid => -1 '
           '| Table.Not_enough => 1')
B = 'body_inflate_table'

# name: (file changed, text before, text after, the proof it must fail
# in, a part of the error it must give), or with a sixth part, the file
# that proof is in.  The text before may be a pair: the text, and how
# many times it stands.
VERSIONS = {
    # ---- What the contract says the function returns, made wrong, in
    # WholeDefs.v.  Each stops the proof of the function, in Whole.v.
    'returns-0-when-the-room-is-not-enough': (
        'WholeDefs', RETURNS,
        '| Table.Built _ _ => 0 | Table.Invalid => -1 '
        '| Table.Not_enough => 0',
        B, 'cannot be unfocused', 'Whole'),
    'returns-0-for-a-refusal': (
        'WholeDefs', RETURNS,
        '| Table.Built _ _ => 0 | Table.Invalid => 0 '
        '| Table.Not_enough => 1',
        B, 'Wrong bullet', 'Whole'),
    'returns-1-for-a-table-built': (
        'WholeDefs', RETURNS,
        '| Table.Built _ _ => 1 | Table.Invalid => -1 '
        '| Table.Not_enough => 1',
        B, 'cannot be unfocused', 'Whole'),
    # ---- What it says the function writes, made wrong.
    'the-table-pointer-not-moved': (
        'WholeDefs',
        '| Table.Built t _ => offset_val (4 * Z.of_nat (length t)) tab',
        '| Table.Built t _ => tab',
        B, 'cannot be unfocused', 'Whole'),
    'the-table-pointer-moved-one-entry-too-far': (
        'WholeDefs',
        '| Table.Built t _ => offset_val (4 * Z.of_nat (length t)) tab',
        '| Table.Built t _ => offset_val (4 * Z.of_nat (S (length t))) tab',
        B, 'cannot be unfocused', 'Whole'),
    'the-root-left-as-it-was-asked': (
        'WholeDefs',
        'match R with Table.Built _ r => nv r | _ => nv bits0 end',
        'match R with Table.Built _ r => nv bits0 | _ => nv bits0 end',
        B, 'cannot be unfocused', 'Whole'),
    'the-table-left-as-it-was-when-one-is-built': (
        'WholeDefs',
        '| Table.Built t _ => c = tabv old t',
        '| Table.Built t _ => c = old',
        B, 'cannot be unfocused', 'Whole'),
    'the-table-left-as-it-was-when-the-room-is-not-enough': (
        'WholeDefs',
        '| Table.Not_enough => Zlength c = Zlength old',
        '| Table.Not_enough => c = old',
        B, 'cannot be unfocused', 'Whole'),
    'the-work-area-left-as-it-was': (
        'Whole',
        '         data_at shw (tarray tushort wn) work1 work;\n',
        '         data_at shw (tarray tushort wn) work0 work;\n',
        B, 'No applicable tactic'),
    # ---- The tables of base values, made wrong.
    'the-base-values-read-from-the-extra-bits': (
        'WholeDefs',
        '  | Table.CODES => nullval | Table.LENS => gv _lbase '
        '| Table.DISTS => gv _dbase',
        '  | Table.CODES => nullval | Table.LENS => gv _lext '
        '| Table.DISTS => gv _dbase',
        B, 'Unable to unify "gv _lbase"', 'Whole'),
    # ---- What the contract asks of the caller, taken away, in Whole.v.
    'lengths-above-15-allowed': (
        'Whole',
        '          Forall (fun l => (l <= 15)%nat) lens;\n',
        '          True;\n',
        B, 'The term "Hall" has type "True"'),
    'more-symbols-than-the-kind-has-allowed': (
        'Whole',
        '          (length lens <= Safe.syms ty)%nat;\n',
        '          True;\n',
        B, 'Cannot find witness'),
    'a-table-of-one-entry-allowed': (
        'Whole',
        'Zlength old = N; 2 <= N <= 65536;',
        'Zlength old = N; 1 <= N <= 65536;',
        B, 'Not convertible'),
    'a-work-area-shorter-than-the-symbols-allowed': (
        'Whole',
        'Zlength work0 = wn; Zlength lens <= wn; wn <= Int.max_unsigned;',
        'Zlength work0 = wn; True; wn <= Int.max_unsigned;',
        B, 'Cannot find witness'),
    'no-room-asked-of-the-caller': (
        'Whole',
        '          RoomFor.room_for ty lens bits0 N)\n',
        '          True)\n',
        B, 'The term "Hroomf" has type "True"'),
    'the-table-only-readable': (
        'Whole',
        'writable_share shc; writable_share sht; writable_share shb;',
        'readable_share shc; writable_share sht; writable_share shb;',
        B, 'Cannot prove writable_share'),
    # ---- Distances, through zlib's own switch.
    'distances-allowed-in-the-contract': (
        'Whole',
        '          ty <> Table.DISTS;\n',
        '          True;\n',
        B, 'The term "Hnd" has type "True"'),
    # The proof of the switch that is ended with a `break`, given
    # zlib's own switch.
    'zlibs-own-switch-for-every-kind': (
        'SetUp',
        ('the_switch_ended', 2),
        'the_switch',
        'switch_ended_ok', 'No matching clauses for match'),
    # The transformation of ../switchended, said to give zlib's own
    # function back.
    'the-transformation-gives-zlibs-own-function': (
        'Applied',
        'end_fun SplitMade.f_inflate_table_split = '
        'Ended.f_inflate_table_ended.',
        'end_fun SplitMade.f_inflate_table_split = '
        'SplitMade.f_inflate_table_split.',
        'ended_is_the_transformation', 'Unable to unify'),
    # The program's table of extra bits for lengths, said to hold the
    # model's base values.
    'the-extra-bits-said-to-be-the-base-values': (
        'Constants',
        'Example lext_is : gvar_init v_lext = as_init Table.lext.',
        'Example lext_is : gvar_init v_lext = as_init Table.lbase.',
        'lext_is', 'Unable to unify'),
    # ---- The client that asks for a distance table.
    # The `break` not added: the client's function is then zlib's own,
    # and not the one proven for distances.
    'the-clients-switch-not-ended': (
        'DistProgram',
        '  option_map (end_program [inftrees_clight._inflate_table])\n',
        '  option_map (fun p => p)\n',
        'table_is_ended', 'Unable to unify'),
    # The table the model builds for the client's two lengths, said to
    # have a third entry.
    'the-clients-table-said-to-have-three-entries': (
        'DistMain',
        '  = Table.Built [Some (16, 1, 1); Some (16, 1, 2)] 1.',
        '  = Table.Built [Some (16, 1, 1); Some (16, 1, 2); None] 1.',
        'the_table', 'Unable to unify'),
    # main said to return 1, which is what inflate_table returns when
    # the room is not enough.
    'the-clients-main-said-to-return-1': (
        'DistMain',
        '    PROP () RETURN (Vint (Int.repr 0)) SEP (TT).',
        '    PROP () RETURN (Vint (Int.repr 1)) SEP (TT).',
        'body_main', 'Attempt to save an incomplete proof'),
    # The hypothesis that the theorem about copies asks, taken away.
    'the-outside-calls-not-asked-to-stay-within-reach': (
        'DistWhole',
        '''  more_permission_same_call -> inline_calls_deterministic ->
  Reach.outside_calls_within_reach ->
  never_goes_wrong dclient_clight.prog.''',
        '''  more_permission_same_call -> inline_calls_deterministic ->
  never_goes_wrong dclient_clight.prog.''',
        'client_never_goes_wrong', 'while it is expected to have type'),
    # ---- The room, in RoomFor.v.
    'room-of-851-for-lengths': (
        'RoomFor',
        'Lemma room_lens lens bits N : 852 <= N ->',
        'Lemma room_lens lens bits N : 851 <= N ->',
        'room_lens', 'Cannot find witness'),
    'room-of-591-for-distances': (
        'RoomFor',
        'Lemma room_dists lens bits N : 592 <= N ->',
        'Lemma room_dists lens bits N : 591 <= N ->',
        'room_dists', 'Cannot find witness'),
    'room-of-127-for-the-code-lengths': (
        'RoomFor',
        '  Forall (fun l => (l <= 7)%nat) lens -> 128 <= N ->',
        '  Forall (fun l => (l <= 7)%nat) lens -> 127 <= N ->',
        'room_codes', 'Cannot find witness'),
    'the-code-lengths-up-to-8': (
        'RoomFor',
        '  Forall (fun l => (l <= 7)%nat) lens -> 128 <= N ->',
        '  Forall (fun l => (l <= 8)%nat) lens -> 128 <= N ->',
        'room_codes', 'The term "F7" has type'),
    # ---- The size of a table that is built, which the contract says.
    # A table said to be shorter than the room: the table of no codes
    # has two entries, and the room may be two.
    'a-table-built-said-to-be-shorter-than-the-room': (
        'WholeDefs',
        '| Table.Built t _ => c = tabv old t /\\ Z.of_nat (length t) <= Zlength old',
        '| Table.Built t _ => c = tabv old t /\\ Z.of_nat (length t) < Zlength old',
        B, 'cannot be unfocused', 'Whole'),
    # The size not said: then what is read back cannot be had from the
    # contract alone.
    'the-size-of-a-table-built-not-said': (
        'WholeDefs',
        '| Table.Built t _ => c = tabv old t /\\ Z.of_nat (length t) <= Zlength old',
        '| Table.Built t _ => c = tabv old t',
        'written_in_memory', 'No such hypothesis: Fits', 'ReadBack'),
    # An entry the model did not write, said to be read back.
    'an-entry-not-written-said-to-be-read': (
        'ReadBack',
        """Lemma written_in_memory i :
  nth i t None <> None ->
  exists e,""",
        """Lemma written_in_memory i :
  exists e,""",
        'written_in_memory', 'No such contradiction'),
    # ---- The room by the table built, in RoomExact.v and
    # RoomWitness.v.
    # The room said to be more than the table: a table may fill it.
    'the-room-said-to-be-more-than-the-table': (
        'RoomExact',
        '  (room_for ty lens bits N <-> Z.of_nat (length t) <= N).',
        '  (room_for ty lens bits N <-> Z.of_nat (length t) < N).',
        'room_exact_on_success', 'The term "Low" has type'),
    # 127 entries said to hold a complete code of the code lengths.
    'a-complete-code-said-to-build-127-entries': (
        'RoomWitness',
        '  | Built t r => length t = 128 /\\ r = 7',
        '  | Built t r => length t = 127 /\\ r = 7',
        'full_code', 'Unable to unify'),
    # The refused distance code said to be built.
    'the-refused-code-said-to-be-built': (
        'RoomWitness',
        '  room_for DISTS dl 10 2048%Z /\\ inflate_table DISTS dl 10 = Not_enough.',
        '  room_for DISTS dl 10 2048%Z /\\ inflate_table DISTS dl 10 <> Not_enough.',
        'ample_but_refused', 'Cannot find a relation to rewrite'),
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
        if not path.name.endswith("Audit.v"):
            shutil.copy(path, where / path.name)
    text = (where / (changed + ".v")).read_text()
    if text.count(before) != times:
        return (f"wrong: ERROR {name}: the text to change is not found "
                f"{'once' if times == 1 else str(times) + ' times'}")
    text = text.replace(before, after)
    (where / (changed + ".v")).write_text(text)
    if fails != changed:
        for unit in (changed,) + tuple(between):
            try:
                done = subprocess.run(["rocq", "compile"] + deeper(flags)
                                      + [unit + ".v"], cwd=where,
                                      capture_output=True, text=True,
                                      timeout=LIMIT)
            except subprocess.TimeoutExpired:
                return (f"wrong: ERROR {name}: {unit}.v, which has to "
                        f"compile, did not within {LIMIT} seconds")
            if done.returncode != 0:
                tail = " / ".join((done.stdout + done.stderr).strip()
                                  .splitlines()[-3:])
                return (f"wrong: ERROR {name}: {unit}.v itself does not "
                        f"compile: {tail}")
        text = (where / (fails + ".v")).read_text()
    try:
        done = subprocess.run(["rocq", "compile"] + deeper(flags)
                              + [fails + ".v"], cwd=where,
                              capture_output=True, text=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        return (f"wrong: ERROR {name}: {fails}.v did not fail within "
                f"{LIMIT} seconds")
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
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    flags = shlex.split(args.flags)
    versions = VERSIONS
    if args.only:
        if args.only not in versions:
            print(f"wrong: ERROR no version `{args.only}`")
            return 1
        versions = {args.only: versions[args.only]}
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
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
