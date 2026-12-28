#!/usr/bin/env python3
"""run_search.py -- compile the two exclusion programs and compare every result with data/exclusions.txt.

  python search/run_search.py            J <= 12 with both programs, except (8,11,92) and (9,12,112), which
                                         search_lists.c takes long for; search_matrix.c also does (8,11,92)
  python search/run_search.py --small    J = 9 and 10 only (seconds)
  python search/run_search.py --all      every cell of data/weights.txt with both C programs
  options: --threads T   --plant NAME (one planted fault; must end with BAD > 0)

The separate (9,13,131) replay uses search_matrix.c and dgr5.cpp as described in README.md.
This driver handles only data/weights.txt. For an excluded cell the program must answer NONE, and the number of rulers and the numbers of search nodes must be
those recorded in data/exclusions.txt.  Cells of data/weights.txt without a record are controls: there a family
exists, the program must find one, and the family is checked against the definition.  EXIT=0 iff BAD=0.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
PROGRAMS = ('search_matrix', 'search_lists')
HEAVY = {(8, 11, 92), (9, 12, 112)}
PLANTS = ('rulers', 'answer', 'budget')


def rows(name):
    with open(os.path.join(DATA, name), encoding='utf-8') as f:
        return [x.split() for x in f if x.strip() and x[0] != '#']


def compile_program(name, words, folder):
    cc = shutil.which('cc') or shutil.which('clang') or shutil.which('gcc')
    if not cc:
        sys.exit('no C compiler found')
    out = os.path.join(folder, '%s%d' % (name, words))
    for flags in (['-O3', '-march=native'], ['-O2']):
        p = subprocess.run([cc, '-std=gnu11', '-Wall', '-Wextra', '-Werror', '-DMASK_WORDS=%d' % words] + flags
                           + ['-o', out, os.path.join(folder, name + '.c'), '-lpthread'],
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if p.returncode == 0:
            return out
    sys.exit('compilation failed: ' + p.stdout.decode('utf-8', 'replace')[-400:])


def is_family(I, J, N, rulers):
    cells = [x for r in rulers for x in r]
    sums = all(len({a + b for i, a in enumerate(r) for b in r[i:]}) == J * (J + 1) // 2 for r in rulers)
    return (len(rulers) == I and all(len(r) == J for r in rulers) and sums and len(set(cells)) == I * J
            and min(cells) >= 1 and max(cells) <= N)


def main(argv):
    mode, threads, plant = 'default', max(1, (os.cpu_count() or 2) // 2), None
    while argv:
        a = argv.pop(0)
        if a in ('--small', '--all'):
            mode = a[2:]
        elif a == '--threads' and argv and argv[0].isdigit() and 1 <= int(argv[0]) <= 64:
            threads = int(argv.pop(0))
        elif a == '--plant' and argv and argv[0] in PLANTS:
            plant = argv.pop(0)
        else:
            print(__doc__)
            return 2
    record = {tuple(int(v) for v in r[:3]): r[3:] for r in rows('exclusions.txt')}
    cells = [tuple(int(v) for v in r[:3]) for r in rows('weights.txt')]
    assert set(record) <= set(cells)
    if plant == 'rulers':
        record[(5, 10, 66)][0] = str(int(record[(5, 10, 66)][0]) + 2)
    if plant == 'answer':
        record[(4, 9, 52)] = ['2690', 'NONE', '2690', 'NONE', '1,1,1,3,0', '1,1,1,3,0']
    folder = tempfile.mkdtemp(prefix='search_')
    bad = count = 0
    start = time.monotonic_ns()
    try:
        for f in ('common.h',) + tuple(p + '.c' for p in PROGRAMS):
            with open(os.path.join(HERE, f), encoding='utf-8') as h:
                text = h.read()
            if plant == 'budget' and f == 'common.h':
                assert text.count('total -= s[i];') == 1
                text = text.replace('total -= s[i];', 'total -= s[i] + s[i];')
            with open(os.path.join(folder, f), 'w', encoding='utf-8') as h:
                h.write(text)
        binary = {(p, w): compile_program(p, w, folder) for p in PROGRAMS for w in ((2, 3) if mode == 'all' else (2,))}
        for J in sorted({c[1] for c in cells}):
            if mode != 'all' and J > 12 or mode == 'small' and J not in (9, 10):
                continue
            for column, program in enumerate(PROGRAMS):
                todo = [c for c in cells if c[1] == J and (mode == 'all' or c not in HEAVY or
                                                           program == 'search_matrix' and c == (8, 11, 92))]
                words = 2 if all(c[2] <= 128 for c in todo) else 3
                cmd = [binary[(program, words)], os.path.join(DATA, 'weights.txt'), str(threads), str(J)]
                p = subprocess.run(cmd + [str(v) for c in todo for v in (c[0], c[2])], stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT)
                out = p.stdout.decode('utf-8', 'replace').replace('\r\n', '\n')
                got = {}
                for m in re.finditer(r'^I=(\d+) J=(\d+) N=(\d+) rulers=(\d+) first=\d+ (NONE|FOUND) seconds=(\d+) '
                                     r'nodes=([\d,]+)\n((?:[\d ]+\n)*)', out, re.M):
                    got[tuple(int(v) for v in m.groups()[:3])] = m.groups()[3:]
                for c in todo:
                    count += 1
                    r, g = record.get(c), got.get(c)
                    if g is None:
                        ok, words_out = False, 'no result: ' + ' '.join(out.split())[-200:]
                    elif r is not None:
                        ok = g[1] == 'NONE' and (g[0], g[1], g[3]) == (r[2 * column], r[2 * column + 1], r[4 + column])
                        words_out = '%s rulers=%s seconds=%s nodes=%s' % (g[1], g[0], g[2], g[3])
                    else:
                        family = [[int(v) for v in x.split()] for x in g[4].strip().split('\n') if x]
                        ok = g[1] == 'FOUND' and is_family(*c, family)
                        words_out = 'control: %s, family %s' % (g[1], 'correct' if ok else 'WRONG')
                    bad += not ok
                    print('%s %-13s I=%d J=%d N=%d %s' % ('ok ' if ok else 'BAD', program, *c, words_out))
                    sys.stdout.flush()
    finally:
        shutil.rmtree(folder, ignore_errors=True)
    print('CELLS=%d BAD=%d threads=%d seconds=%d FloatOps=0' % (count, bad, threads,
                                                                (time.monotonic_ns() - start) // 1000000000))
    print('EXIT=%d' % (1 if bad else 0))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
