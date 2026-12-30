# How many priors guarantee a prescribed separation?

Let n ≥ 2, ε ≥ 0 and t = 1 − nε > 0. Fix priors with every mass at least ε.
For every failed refinement A ≰ B require some pair p,q in the family with

    TV(A_*p,A_*q) ≥ TV(B_*p,B_*q) + γ.

The pair can depend on the comparison. All probabilities are population values.

## Exact minimum for every positive margin

[Rank.lean](../InformationInheritance/Rank.lean) proves
`minimum_positive_margin`. Exactly n priors are necessary and sufficient for
**every** 0 < γ ≤ t. The prior family need not be closed under permutations.
The lower bound even holds when one requires only correct comparison by TV,
without specifying any positive margin. At γ = 0 the weak gap inequality in
`Margin` is vacuous for any nonempty family because one can use the same prior
twice. Exact order detection in `Tests` is a different condition.

### Why fewer probes always miss a failure

Write P for the matrix whose rows are the priors. If P has fewer rows than
states, it has a nonzero null vector. That vector is a function on states
with zero expectation under every prior. For a nonempty family it cannot
be a nonzero constant. The empty family misses every failed comparison.

More generally suppose a nonconstant function has equal expectations across
the family. Rescale it to a function v in [0,1], with maximum at x and minimum
at y. Let A report whether the state is x. Let B merge only x and y. A does
not factor through B.

The function g = v − 1_{x} vanishes at x and y, stays in [0,1] and factors
through B. For any two priors p and q in the family,

    TV(A_*p,A_*q) = |p(x) − q(x)| = |E_p g − E_q g| ≤ TV(B_*p,B_*q).

The last inequality holds because a [0,1]-valued statistic cannot separate
two laws more than total variation. Thus every numerical comparison misses
this failure. The Lean proof establishes injectivity of the expectation map
and then applies the finite dimension inequality. The canonical probes give
the matching upper bound at all feasible margins simultaneously.

### A practical diagnostic

A rank-deficient test matrix gives a concrete missed comparison by taking
extrema of a null vector. Full rank alone does not certify a test matrix.
For example, divide the rows (1,1,8), (2,3,5), (3,4,3) by ten. The matrix is
invertible, but the first two coordinates always move in the same direction.
Merging them therefore preserves all pairwise TV distances and hides the
loss from testing against the identity. This example is illustrative and
has not been formalized in Lean.

## Additional verified results

[Margin.lean](../InformationInheritance/Margin.lean) proves the canonical family
works for every γ ≤ t. Each state x must have some prior within t−γ in TV
of its canonical probe (floor ε plus t concentrated at x). At γ = t this
is equivalent to containing every canonical probe. Thus the set of distinct
probes is uniquely minimal at the optimum. Repetitions and supersets are
allowed. Moving each probe by at most δ costs at most 4δ in margin.

[LowerMargin.lean](../InformationInheritance/LowerMargin.lean) proves
`minimum_margin`. For t/3 < γ ≤ t, exactly n priors are necessary and
sufficient, without assuming any symmetry. The strict inequality matters.

1. Compare the indicator of x with the map merging only x,y. The resulting
   pair of priors differs by at least γ in opposite directions at x and y.
   Other coordinates may change.
2. Subtract ε from each coordinate. Each row of residual masses totals t,
   so at most two coordinates reach γ. If some row reaches 2γ at a state,
   count that state only on such rows. Each of these rows serves it alone.
3. Otherwise count the state wherever it reaches γ. If it shares a counted
   row with y, the comparison in step 1 gives another row serving x.
   Indeed, using the shared row as the higher x witness would force a
   residual of at least 2γ elsewhere at y, contrary to y being counted there.
4. Give an exclusive incidence weight two and each shared incidence weight
   one. Every state receives at least two and every row gives at most two.

[Separation.lean](../InformationInheritance/Separation.lean) gives an explicit
counterexample to necessity of equality tests for fixed TV. Its rows are
(0.75, 0.125, 0.125), (0.1, 0.8, 0.1), (0.1, 0.1, 0.8).
They guarantee γ = 0.5. Merging the first two states leaves distinct masses
at the third, so equality tests cannot detect this loss.

## Independent grid checks

Run `python3 docs/check_margins.py`. This independent finite search uses
normalized residual priors (p−ε)/t. Output TV differences scale by t because
the common baseline cancels. On a denominator-d grid, every positive margin
is at least t/d. The test needs only binary cuts separating x,y against the
map merging x,y alone. Necessity follows by testing these failures directly.
For sufficiency, choose a pair separated by A and merged by B. A binary cut
of A separating the pair is a postprocessing of A, and B factors through
the single merge. Data processing gives the required inequality.

| Residual denominator | States tested | Families of size n−1 |
|---|---|---:|
| 3 | 3–6 | 3,873,361 |
| 4 | 3–5 | 923,545 |
| 6 | 3–4 | 95,662 |

None of the 4,892,568 enumerated families across these grids detected every
failure. Smaller families extend to size n−1, so they also fail on each grid.
These are grid-restricted computations, not Lean proofs about continuous
choices of priors. The rank proof now covers the full range, including the grids
and the one-third endpoint. The earlier counting threshold reflects the
proof technique. Publication priority has not been assessed for the rank proof.

## Application boundary

A deterministic sensor replacement B can be checked against an existing
sensor A in a simulator that supplies exact output laws under chosen state
mixtures. The canonical tests detect any lost distinction. If all four
output laws in a comparison are each within δ of their nominal laws in TV,
the observed difference can move by at most 4δ by the triangle inequality.
This does not provide a sample size or a statistical confidence level.
