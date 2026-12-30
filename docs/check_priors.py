"""Exhaustive small check of the restricted-prior theorem, using integer weights."""
from itertools import combinations, product

def partitions(n):
    if n == 0:
        yield ()
        return
    for prefix in partitions(n - 1):
        for x in range(max(prefix, default=-1) + 2):
            yield prefix + (x,)

def equal_pairs(values):
    return {ij for ij in combinations(range(len(values)), 2)
            if values[ij[0]] == values[ij[1]]}

def law(p, a):
    return tuple(sum(w for w, label in zip(p, a) if label == i)
                 for i in range(max(a) + 1))

for n in (2, 3, 4):
    # All distributions with coordinates in {0, 1/2, 1}.
    grid = [p for p in product(range(3), repeat=n) if sum(p) == 2]
    observations = list(partitions(n))
    kernels = list(map(equal_pairs, observations))
    pairs = set(combinations(range(n), 2))
    smallest = n + 1
    for mask in range(1 << len(grid)):
        family = [p for i, p in enumerate(grid) if mask >> i & 1]
        tests = [equal_pairs([law(p, a) for p in family]) for a in observations]
        faithful = all((ka <= kb) == (ta <= tb)
                       for ka, ta in zip(kernels, tests) for kb, tb in zip(kernels, tests))
        covered = {tuple(i for i in range(n) if p[i] != q[i])
                   for p, q in combinations(family, 2)}
        assert faithful == (pairs <= covered)
        if faithful:
            smallest = min(smallest, len(family))
    assert smallest == n
    print(n, 'states,', 1 << len(grid), 'families, minimum', smallest)
