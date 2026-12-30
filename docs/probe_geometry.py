"""Exact total variation certificate for finite rational probe matrices."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from typing import NamedTuple


class Certificate(NamedTuple):
    margin: Fraction
    cut: tuple
    merge: tuple
    best_rows: tuple


def certificate(rows):
    """Return the worst cut/merge and a maximizing row pair, using zero-based indices."""
    p = [tuple(map(Fraction, row)) for row in rows]
    if not p or len(p[0]) < 2 or any(
        len(row) != len(p[0]) or min(row) < 0 or sum(row) != 1 for row in p
    ):
        raise ValueError("Supply nonempty probability rows of equal length n >= 2")
    states = range(len(p[0]))
    differences = []
    for i, j in combinations_with_replacement(range(len(p)), 2):
        d = tuple(a - b for a, b in zip(p[i], p[j]))
        differences.append((sum(map(abs, d)), d, (i, j)))
    worst = None
    for x, y in combinations(states, 2):
        merged = [((norm - abs(d[x]) - abs(d[y]) + abs(d[x]+d[y])) / 2, d, pair)
                  for norm, d, pair in differences]
        rest = [z for z in states if z != x and z != y]
        for mask in range(1 << len(rest)):
            cut = (x,) + tuple(z for k, z in enumerate(rest) if mask >> k & 1)
            gap, pair = max((abs(sum(d[z] for z in cut)) - b, pair)
                            for b, d, pair in merged)
            if worst is None or gap < worst.margin:
                worst = Certificate(gap, cut, (x, y), pair)
                if not gap:  # Diagonal pairs guarantee a nonnegative optimum.
                    return worst
    return worst


def exhaustive(rows):
    """Independent reference using all partitions and direct block sums."""
    def partitions(n):
        if n == 0:
            yield ()
            return
        for a in partitions(n-1):
            for label in range(max(a, default=-1) + 2):
                yield a + (label,)

    def distance(a, p, q):
        return sum(abs(sum(p[i]-q[i] for i, v in enumerate(a) if v == b))
                   for b in set(a)) / 2

    n = len(rows[0])
    scores = {a: [distance(a, p, q) for p, q in combinations_with_replacement(rows, 2)]
              for a in partitions(n)}
    return min(max(x-y for x, y in zip(sa, sb))
               for a, sa in scores.items() for b, sb in scores.items()
               if any(a[i] != a[j] and b[i] == b[j] for i, j in combinations(range(n), 2)))


if __name__ == '__main__':
    from random import Random
    rng = Random(17)
    for n in range(2, 6):
        for trial in range(20):
            rows = []
            for i in range(n):
                w = [rng.randrange(1, 10) for _ in range(n)]
                if trial % 2:
                    w[i] += 10*n
                rows.append(tuple(Fraction(x, sum(w)) for x in w))
            assert certificate(rows).margin == exhaustive(rows)
    print("80 comparisons against all partitions passed")
    for example in [((1, 1, 8), (2, 3, 5), (3, 4, 3)),
                    ((30, 5, 5), (4, 32, 4), (4, 4, 32))]:
        print(certificate([[Fraction(x, sum(row)) for x in row] for row in example]))
