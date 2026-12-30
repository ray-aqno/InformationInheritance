"""Rational checks of the informal constructions in audit-sharpness.md."""
from fractions import Fraction as Q
from probe_geometry import certificate


def endpoints(n, r):
    def vertex(i):
        return [Q(i == j) for j in range(n)]

    def mix(p, q, u):
        return [(1-u)*x + u*y for x, y in zip(p, q)]

    upper = [mix(vertex(i), vertex(1), r) for i in range(n)]
    threshold, uniform = Q(1, min(n, 3)), Q(1, n)
    a = min(r, threshold)
    lower = [vertex(i) for i in range(n)]
    lower[0] = mix(vertex(0), vertex(min(2, n-1)), a)
    lower[1] = mix(vertex(1), vertex(0), a)
    if r > 1-uniform:
        lower = [[1-r]*(n-1) + [1-(n-1)*(1-r)]] * n
    elif r > threshold:
        u = (r-threshold)/(1-uniform-threshold)
        lower = [mix(row, [uniform]*n, u) for row in lower]
    return lower, upper


if __name__ == '__main__':
    count = 0
    for n in range(2, 6):
        for k in range(13):
            r = Q(k, 12)
            for rows, expected in zip(endpoints(n, r), [max(0, 1-min(n, 3)*r), 1-r]):
                assert all(rows[i][i] >= 1-r and rows[i][0] <= 1-r for i in range(n))
                assert 1-min(map(max, zip(*rows))) == r
                assert certificate(rows).margin == expected
                count += 1
    print(count, 'rational endpoint checks passed')
