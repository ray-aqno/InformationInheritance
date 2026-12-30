"""Exact grid search on residual laws. All comparisons use integer arithmetic."""
from itertools import combinations, combinations_with_replacement
from math import comb


def search(n, denominator):
    # Residual laws sum to one after division by denominator.
    states = range(n)
    rows = [tuple(c.count(x) for x in states)
            for c in combinations_with_replacement(states, denominator)]
    # A binary cut separating x,y versus B merging only x,y suffices:
    # A is the least informative such binary witness for a chosen event,
    # B is the most informative observation merging the pair.
    tests = [(x, y, tuple(i for i in states if mask >> i & 1))
             for x, y in combinations(states, 2) for mask in range(1 << n)
             if mask >> x & 1 and not mask >> y & 1]
    full = (1 << len(tests)) - 1
    covered = {}
    for i, j in combinations(range(len(rows)), 2):
        d = [a - b for a, b in zip(rows[i], rows[j])]
        total = sum(map(abs, d)) // 2
        mask = 0
        for bit, (x, y, cut) in enumerate(tests):
            merge = total - (abs(d[x]) + abs(d[y]) - abs(d[x] + d[y])) // 2
            if abs(sum(d[k] for k in cut)) > merge:
                mask |= 1 << bit
        covered[i, j] = mask
    # Every smaller family extends to size n-1. A positive grid gap is >= 1/denominator.
    count = 0
    for family in combinations(range(len(rows)), n - 1):
        seen = 0
        for pair in combinations(family, 2):
            seen |= covered[pair]
        if seen == full:
            return [rows[i] for i in family]
        count += 1
    assert count == comb(len(rows), n - 1)
    print(f'n={n}, denominator={denominator}, families={count}, no smaller family')
    return None


if __name__ == '__main__':
    for denominator, largest in [(3, 6), (4, 5), (6, 4)]:
        for n in range(3, largest + 1):
            witness = search(n, denominator)
            if witness:
                print(n, denominator, witness)
