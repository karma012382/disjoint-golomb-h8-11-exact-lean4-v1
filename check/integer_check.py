#!/usr/bin/env python3
"""integer_check.py -- independent exact-integer checks for the values H(I,J).

  python check/integer_check.py                all rows; ends with BAD=0 and EXIT=0
  python check/integer_check.py --plant NAME   repeat with one planted fault; EXIT=1 when it is caught

H(I,J) is the least N such that {1,...,N} contains I pairwise disjoint Golomb rulers with J marks.

Rows
  A  every family in data/families.json satisfies the definition and equals the list in the Lean module
  B  every partition of {1,...,I*J} does so too, and for each J the values I0 <= I < 2*I0 are all present
  C  data/values.json: H(I+1,J) >= H(I,J) + 1, H(I,J) >= I*J, and every value has its family
  D  the theorems with an exclusion hypothesis, data/values.json and data/exclusions.txt name the same cells
  E  data/weights.txt: one symmetric weight vector for every excluded cell
  F  small cells computed from the definition alone, by a search that uses no weights
  G  the numbers of rulers in data/exclusions.txt, counted again for some cells
The exclusions for the larger cells are the results of the two C programs in search/; row D checks that both
have a complete record, and `python verify.py --search` repeats the computation.
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
PLANTS = ('mark', 'missing-ruler', 'outside', 'repeated-ruler', 'transcription', 'partition', 'seed', 'value',
          'record', 'counts', 'weights', 'small', 'rulers')
SMALL = [(I, J) for J, top in ((3, 1), (4, 2), (5, 3), (6, 3), (7, 4), (8, 1)) for I in range(1, top + 1)]
SMALL_EXCLUDED = [(1, 9, 44), (2, 9, 45), (3, 9, 48), (4, 9, 51), (2, 10, 58), (3, 10, 60)]
COUNTED = [(5, 9, 53), (4, 10, 63)]


def text(*parts):
    with open(os.path.join(ROOT, *parts), encoding='utf-8') as f:
        return f.read().replace('\r\n', '\n')


def golomb(marks):
    sums = set()
    for i, a in enumerate(marks):
        for b in marks[i:]:
            if a + b in sums:
                return False
            sums.add(a + b)
    return True


def is_family(I, J, N, rulers):
    cells = [x for r in rulers for x in r]
    return (len(rulers) == I and all(len(r) == J and golomb(r) for r in rulers) and len(set(cells)) == len(cells) == I * J
            and min(cells) >= 1 and max(cells) <= N)


def lean_text(folder):
    base = os.path.join(ROOT, 'src', 'DisjointGolomb', folder)
    return ''.join(text('src', 'DisjointGolomb', folder, f) for f in sorted(os.listdir(base)) if f.endswith('.lean'))


def lean_families(source, pattern):
    out = {}
    for m in re.finditer(r'^theorem %s : HasDGR (\d+) (\d+) (\d+) := chk_has \[(.*?)\] \(by decide \+kernel\)$' % pattern,
                         source, re.S | re.M):
        I, J, N = (int(v) for v in m.groups()[-4:-1])
        out[(I, J, N)] = [[int(v) for v in re.findall(r'\d+', r)] for r in re.findall(r'\[([\d,\s]+)\]', m.groups()[-1])]
    return out


def rulers_in(J, N):
    """All Golomb rulers with J marks in {1,...,N} as bit masks (bit x = mark x)."""
    out = []
    shortest = [0, 0]                                       # lengths found by the same routine

    # Fix the first mark at 1, then translate every completed ruler.
    # Bit k of back records a mark k places behind last. Bit g of free
    # says that last+g could be added without repeating a difference.
    def walk(last, left, marks, back, diffs, free, room):
        if left == 0:
            for shift in range(room - last + 1):
                out.append(marks << shift)
            return
        # After the next mark, the last left marks span at least shortest[left].
        limit = room - last - shortest[left]
        if limit <= 0:
            return
        choices = free & ((1 << (limit + 1)) - 1)
        while choices:
            bit = choices & -choices
            choices -= bit
            g = bit.bit_length() - 1
            x = last + g
            # New differences from x to old marks are back << g.
            # For a later y, first require that it could follow the old marks.
            # Then y-x must avoid all differences. A collision y-a = x-b
            # for old a,b would give y-x = a-b and is already excluded.
            new = back << g
            used = diffs | new
            walk(x, left - 1, marks | (1 << x), new | 1, used, (free >> g) & ~used & ~1, room)

    def enumerate_from_one(r, room):
        out.clear()
        walk(1, r - 1, 2, 1, 0, (1 << room) - 2, room)

    for r in range(2, J):
        L = shortest[-1] + 1
        while True:
            enumerate_from_one(r, L + 1)
            if out:
                break
            L += 1
        shortest.append(L)
    enumerate_from_one(J, N)
    return out


def exists(I, J, N, rulers):
    """Does {1,...,N} contain I disjoint rulers?  The least undecided integer is used by a ruler or left free."""
    by_least = {}
    for m in rulers:
        if not m >> (N + 1):
            by_least.setdefault((m & -m).bit_length() - 1, []).append(m)
    failed = set()

    def go(x, used, left):
        if left == 0:
            return True
        while x <= N and used >> x & 1:
            x += 1
        free = N - x + 1 - bin(used >> x).count('1')
        if free < left * J or (x, used, left) in failed:
            return False
        failed.add((x, used, left))
        return any(go(x + 1, used | m, left - 1) for m in by_least.get(x, ()) if not m & used) or \
            go(x + 1, used | 1 << x, left)
    return go(1, 0, I)


def main(argv):
    plant = None
    if argv:
        if len(argv) != 2 or argv[0] != '--plant' or argv[1] not in PLANTS:
            print(__doc__)
            print('plants: ' + ' '.join(PLANTS))
            return 2
        plant = argv[1]
    total = failures = 0

    def row(letter, title, count, bad):
        nonlocal total, failures
        total += count
        failures += len(bad)
        print('%s %-62s %7d %s' % (letter, title, count, 'ok' if not bad else 'BAD %d: %s' % (len(bad), bad[0])))

    data = json.loads(text('data', 'families.json'))
    families = {(f['I'], f['J'], f['N']): f['rulers'] for f in data['families']}
    partitions = {(f['I'], f['J']): f['rulers'] for f in data['partitions']}
    table = json.loads(text('data', 'values.json'))
    value = {int(J): {int(I): N for I, N in c['values'].items()} for J, c in table['columns'].items()}
    regular = {int(J): c['regular_from'] for J, c in table['columns'].items()}
    bounds = [(b['I'], b['J'], b['lower'], b['upper']) for b in table['bounds']]
    lines = [x.split() for x in text('data', 'exclusions.txt').split('\n') if x and x[0] != '#']
    record = {(int(a[0]), int(a[1]), int(a[2])): a[3:] for a in lines}
    weights = {}
    for x in text('data', 'weights.txt').split('\n'):
        if x and x[0] != '#':
            v = [int(t) for t in x.split()]
            weights[tuple(v[:3])] = v[3:]
    target = families[(8, 11, 93)]
    if plant == 'mark':
        target[0][1] += 1
    if plant == 'missing-ruler':
        target.pop()
    if plant == 'outside':
        target[1][target[1].index(93)] = 94
    if plant == 'repeated-ruler':
        target[7] = list(target[0])
    if plant == 'partition':
        partitions[(9, 11)][0][0], partitions[(9, 11)][1][0] = partitions[(9, 11)][1][0], partitions[(9, 11)][0][0]
        partitions[(9, 11)][0][1] = partitions[(9, 11)][1][1]
    if plant == 'seed':
        del partitions[(17, 11)]
    if plant == 'value':
        value[8][2] = 38
    if plant == 'record':
        record[(8, 11, 92)][1] = 'PARTIAL'
    if plant == 'counts':
        nodes = record[(8, 11, 92)][4].split(',')
        record[(8, 11, 92)][4] = ','.join([str(int(nodes[0]) + 1)] + nodes[1:])
    if plant == 'weights':
        weights[(9, 12, 112)][3] += 1
    if plant == 'small':
        value[6][3] = 20
    if plant == 'rulers':
        record[(5, 9, 53)][0] = str(int(record[(5, 9, 53)][0]) + 2)

    lean = lean_text('Bounds')
    listed = lean_families(lean, r'has_\d+_\d+_\d+')
    if plant == 'transcription':
        listed[(8, 11, 93)][2], listed[(8, 11, 93)][3] = listed[(8, 11, 93)][3], [1] * 11
    bad = ['family %d %d %d' % k for k, r in families.items() if not is_family(*k, r)]
    bad += ['Lean list %d %d %d' % k for k in sorted(set(families) | set(listed)) if families.get(k) != listed.get(k)]
    row('A', '%d families' % len(families), sum(I * J * (J + 1) // 2 + I * J for I, J, _ in families) + len(families), bad)

    seeds = {(I, J): r for (I, J, N), r in lean_families(lean_text('Partitions'), r'partition_\d+_\d+').items() if N == I * J}
    bad = ['partition %d %d' % k for k, r in partitions.items() if not is_family(*k, k[0] * k[1], r)]
    bad += ['Lean list %d %d' % k for k in sorted(set(partitions) | set(seeds)) if partitions.get(k) != seeds.get(k)]
    bad += ['no partition for I=%d J=%d' % (I, J) for J, start in regular.items() if start
            for I in range(start, 2 * start) if (I, J) not in partitions]
    row('B', '%d partitions of {1,...,I*J}, all I0 <= I < 2*I0' % len(partitions),
        sum(I * J * (J + 1) // 2 + I * J for I, J in partitions) + len(partitions), bad)

    bad, count = [], 0
    if sorted(value) != list(range(1, 16)):
        bad.append('columns')
    for J, column in value.items():
        cells = sorted(column.items())
        if regular[J]:
            if [I for I, _ in cells] != list(range(1, len(cells) + 1)):
                bad.append('column %d has a gap' % J)
            known_from = regular[J] if J != 13 else 9
            if len(cells) != known_from - 1:
                bad.append('column %d: number of values' % J)
            if len(cells) == regular[J] - 1:
                cells.append((regular[J], regular[J] * J))
        bad += ['H(%d,%d) < H(%d,%d) + 1' % (b, J, a, J) for (a, x), (b, y) in zip(cells, cells[1:]) if y < x + b - a]
        bad += ['H(%d,%d) < I*J' % (I, J) for I, N in cells if N < I * J]
        bad += ['no family for H(%d,%d)' % (I, J) for I, N in column.items() if J >= 9 and (I, J, N) not in families]
        count += 3 * len(cells)
    for I, J, low, high in bounds:
        count += 2
        reason = low == I * J or (I, J, low - 1) in record or low == value[J].get(I - 1, -1) + 1
        bad += [] if reason and (high is None or low < high) else ['bounds for (%d,%d)' % (I, J)]
        if high is not None:
            count += 1
            if (I, J, high) not in families:
                bad.append('no family for upper bound (%d,%d,%d)' % (I, J, high))
    row('C', 'table of values and bounds', count, bad)

    conditional = {}
    for m in re.finditer(r'^theorem H_(\d+)_(\d+)_of_excluded \(h : \u00ac HasDGR (\d+) (\d+) (\d+)\) : IsH (\d+) (\d+) (\d+) :=',
                         lean, re.M):
        a, b, I, J, M, K, L, N = (int(v) for v in m.groups())
        if (a, b) == (I, J) == (K, L) and M + 1 == N:
            conditional[(I, J)] = N
    want = {(I, J): N for J, c in value.items() if J >= 9 for I, N in c.items()}
    bad = ['conditional theorem H(%d,%d)' % k for k in sorted(set(conditional) | set(want)) if conditional.get(k) != want.get(k)]
    needed = [(I, J, N - 1) for (I, J), N in want.items()] + \
        [(I, J, low - 1) for I, J, low, _ in bounds if low not in (I * J, value[J].get(I - 1, -1) + 1)]
    for k in needed:
        r = record.get(k)
        if r is None or len(r) != 6 or r[1] != 'NONE' or r[3] != 'NONE':
            bad.append('record of the exclusion %d %d %d' % k)
        elif [2 * int(v) for v in r[4].split(',')][:1] != [int(v) for v in r[5].split(',')][:1] or r[0] != r[2] \
                or r[4].split(',')[-1] != '0' or r[5].split(',')[-1] != '0' or len(r[4].split(',')) != k[0] + 1:
            bad.append('counts of the exclusion %d %d %d' % k)
    allowed = set(needed) | {(1, J, value[J][1] - 1) for J in range(3, 9)}
    bad += ['unexpected record %d %d %d' % k for k in record if k not in allowed]
    row('D', '%d conditional values, %d exclusion records' % (len(conditional), len(record)), len(want) + 4 * len(needed), bad)

    bad = ['no weights for %d %d %d' % k for k in record if k not in weights]
    bad += ['weights of %d %d %d' % k for k, w in weights.items() if len(w) != k[2] or w != w[::-1] or min(w) < 0]
    row('E', '%d weight vectors' % len(weights), len(weights) + len(record), bad)

    bad, count = [], 0
    for I, J in SMALL:
        N = I * J
        listing = rulers_in(J, value[J][I])
        while not exists(I, J, N, listing):
            N += 1
            if N > value[J][I]:
                break
        if N != value[J][I]:
            bad.append('H(%d,%d) = %d' % (I, J, N))
        count += value[J][I] - I * J + 1
    ruler_count = {}
    for I, J, N in SMALL_EXCLUDED:
        listing = rulers_in(J, N)
        ruler_count[(I, J, N)] = len(listing)
        if exists(I, J, N, listing):
            bad.append('exclusion %d %d %d' % (I, J, N))
        count += 1
    row('F', '%d values and %d exclusions from the definition' % (len(SMALL), len(SMALL_EXCLUDED)), count, bad)

    for I, J, N in COUNTED:
        ruler_count[(I, J, N)] = len(rulers_in(J, N))
    bad = ['%d rulers for %d %d %d' % ((c,) + k) for k, c in ruler_count.items() if record[k][0] != str(c)]
    row('G', 'numbers of rulers', len(ruler_count), bad)

    code = 0 if failures == 0 else 1
    print('CHECKS=%d' % total)
    print('BAD=%d' % failures)
    print('FloatOps=0')
    print('EXIT=%d' % code)
    return code


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
