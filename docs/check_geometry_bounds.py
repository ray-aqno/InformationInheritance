"""Exact rational checks for the four-state example in near-optimal.md."""
from fractions import Fraction as Q
from probe_geometry import certificate, exhaustive


def example(floor, delta):
    t = 1 - 4 * floor
    assert 0 <= delta <= t / 3
    residual = [[t-delta, 0, delta, 0], [0, t-delta, 0, delta],
                [0, 0, t, 0], [0, 0, 0, t]]
    rows = [[floor + x for x in row] for row in residual]
    radius = max(t - max(column) for column in zip(*residual))
    assert radius == delta
    assert certificate(rows).margin == exhaustive(rows) == t - 3 * radius


if __name__ == '__main__':
    for floor in [Q(0), Q(1, 20), Q(1, 5)]:
        for j in range(13):
            example(floor, (1 - 4 * floor) * Q(j, 36))
    print('39 exact four-state checks passed')
