# Complete attainable radius–margin region

[Region.lean](../InformationInheritance/Region.lean) proves
`InformationInheritance.Region.attainable_iff`. Fix a finite state space of
size n ≥ 2, an index set of size m ≥ n, and ε ≥ 0. Each row is a probability
distribution with every mass at least ε. Rows may repeat. Put t = 1 − nε.

A family with exact covering radius R and exact guaranteed margin M exists
if and only if

    0 ≤ R ≤ t,     max(0, t − min(n,3)R) ≤ M ≤ t − R.

The Lean predicate `Inside` leaves R ≤ t implicit in 0 ≤ M ≤ t − R.
At saturation, t = 0, only (0,0) is possible. A negative budget gives an
empty region. No claim is made here for m < n.

## Meaning of exactness

The radius is the least TV distance bound such that each canonical prior
(floor ε everywhere and excess t on one state) has a family member within
that bound. The margin is the greatest additive gap guaranteed for *every*
failed deterministic refinement, measured by the difference in output TV
on a single pair of probes chosen for that failure. The definitions use
`IsLeast` and `IsGreatest`. Equal row indices are allowed. Zero margin
means some failure cannot be detected strictly in this finite model.

## Necessity

The [coverage argument](near-optimal.md) gives M ≤ t−R and M ≥ t−3R.
For n = 2 the reading that loses a distinction must be constant. Its TV
is zero, so the triangle inequality costs only R for each of the two
perturbed priors, giving M ≥ t−2R.

## Direct construction for any requested point

Choose distinct x,y. Choose a third state z when available, otherwise z=y.
Write a = t−R and d = (a−M)/(min(n,3)−1). The region guarantees 0 ≤ d ≤ R
and d ≤ a. Define D(x)=z, D(y)=x and D(i)=i elsewhere. Use one row per state

    Pᵢ = ε·1 + (R−d)e_y + a eᵢ + d e_{D(i)}.

Here eᵢ is a point mass. All rows sum to one. Repeat any rows to reach m.

- Each diagonal excess is at least a. The x column has maximum excess
  exactly a. The vertex distance formula gives radius R.
- The common background cancels from every comparison. For a cut separating
  i and j, rows i and j give at least a−d on that cut. Merging i and j
  leaves at most d of separation, or zero for two states. Thus the margin
  is at least M.
- To prove tightness isolate x and merge x with y. For n ≥ 3 the cut masses
  after subtracting the common background are a, d, 0 for rows x, y, other.
  The merged event {x,y} has masses a, a+d, 0. Comparing absolute differences
  gives an upper bound a−2d on the advantage of every pair. For n = 2 the
  merged event has the same mass in both rows and the cut gives a−d.

For example, take n=3, ε=0.1, R=0.2, M=0.3. Then a=0.5 and d=0.1.
Choosing x=0 and y=1 gives rows (0.6,0.2,0.2), (0.2,0.7,0.1),
(0.1,0.2,0.7). The feasible interval at this radius is [0.1,0.5].

## Reproduction

Run `lake build` for the proof. Run `python3 docs/check_region.py` for
272 exact rational checks with two through five states. The script measures
distances directly and compares all partitions independently of the Lean
construction proof. This is a population result. Publication priority
for the complete region and this direct construction remains unconfirmed.
