"""Same input hull, different fixed-family margin. Integer masses in quarters."""
from itertools import combinations
from fractions import Fraction

# All five partitions of three states. Each tuple assigns one label per state.
partitions = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 2)]


def tv(a, p, q):
    return Fraction(sum(abs(sum(p[i]-q[i] for i in range(3) if a[i] == label))
                        for label in set(a)), 8)


def margin(rows):
    pairs = [(p, q) for p in rows for q in rows]
    return min(max(tv(a, p, q)-tv(b, p, q) for p, q in pairs)
               for a in partitions for b in partitions
               if any(a[x] != a[y] and b[x] == b[y] for x, y in combinations(range(3), 2)))


if __name__ == '__main__':
    common = [(0, 0, 4), (0, 2, 2), (2, 2, 0)]
    for end, expected in [(1, 0), (2, Fraction(1, 4))]:
        extra = tuple((x+y)//2 for x, y in zip(common[0], common[end]))
        assert all(2*z == x+y for z, x, y in zip(extra, common[0], common[end]))
        rows = common + [extra]
        radius = 1-Fraction(min(map(max, zip(*rows))), 4)
        assert radius == Fraction(1, 2) and margin(rows) == expected
        print(extra, 'in quarters, radius', radius, 'margin', expected)
