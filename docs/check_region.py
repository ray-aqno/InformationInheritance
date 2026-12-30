"""Check the direct construction against independent exact partition enumeration."""
from fractions import Fraction as Q
from probe_geometry import exhaustive


def design(n, m, floor, radius, margin):
    """Return rational rows in the specified order, repeating rows cyclically."""
    if n < 2 or m < n:
        raise ValueError("Require m >= n >= 2")
    e, r, g = map(Q, (floor, radius, margin))
    t = 1 - n*e
    if min(e, r, g) < 0 or not t-min(n, 3)*r <= g <= t-r:
        raise ValueError("Outside the attainable region")
    a = t-r
    d = (a-g)/(min(n, 3)-1)
    rows = []
    for k in range(m):
        i = k % n
        j = min(n-1, 2) if i == 0 else (0 if i == 1 else i)
        row = [e]*n
        row[1] += r-d
        row[i] += a
        row[j] += d
        rows.append(row)
    return rows


if __name__ == '__main__':
    count = 0
    for n in range(2, 6):
        for m in (n, n+2):
            for e in (Q(0), Q(1, 2*n), Q(1, n)):
                t = 1-n*e
                for k in (0, 1, 2, 3, 5, 6):
                    r = t*k/6
                    lo, hi = max(Q(0), t-min(n, 3)*r), t-r
                    for g in {lo, (lo+hi)/2, hi}:
                        rows = design(n, m, e, r, g)
                        assert all(sum(row) == 1 and min(row) >= e for row in rows)
                        vertices = [[e + (i == j)*t for j in range(n)] for i in range(n)]
                        assert max(min(sum(map(abs, (p-q for p, q in zip(row, v))))/2
                                       for row in rows) for v in vertices) == r
                        assert exhaustive(rows) == g
                        count += 1
    print(count, 'exact region checks passed')
