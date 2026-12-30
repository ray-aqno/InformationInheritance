# Geometry of near-optimal probe families

Fix n ≥ 2 states, a common mass floor ε and a finite nonempty family with
matrix P (rows are priors). Write t = 1 − nε > 0. Let M be its largest
guaranteed TV margin and let vₓ be the canonical prior with mass ε everywhere
plus t at x. Distances and margins below use exact population laws.

## Column maxima give a fast certificate

Define the directed covering radius from the vertices to the family by

    R = maxₓ minᵢ TV(Pᵢ, vₓ) = t − minₓ maxᵢ (Pᵢₓ − ε).

The second formula follows from [vertex_distance](../InformationInheritance/NearOptimal.lean).
It takes one pass over the matrix, O(mn) operations for m rows. Additional
interior rows incur no penalty. This is a directed distance because every
vertex needs a nearby row, while extra rows need not be close to vertices.

The following bounds summarize the Lean implications for finite families.

    max(0, t − 3R) ≤ M ≤ t − R.

- [Margin.stable](../InformationInheritance/Margin.lean) gives the upper
  bound. A gap γ requires a row within t−γ of each vertex.
- [margin_of_cover and margin_of_columns](../InformationInheritance/NearOptimal.lean)
  give the lower bound. For a failed comparison choose states x,y separated
  by A and merged by B. Nearby rows retain at least t−2R separation under A.
  Under B their shared floor and the common reading of x,y give overlap of at
  least nε + (t−R), so their distance is at most R. This improves the generic
  4R perturbation penalty for this particular reference family.
- At R = 0, optimality is equivalent to containing every canonical vertex.
  Above a guaranteed margin of t/2, with exactly n rows, `Margin.unique_matching`
  provides a unique permutation matching each vertex to a row within t−γ.
  Two coordinates in one row cannot both carry excess above t/2.

For a target γ, accept if γ + 3R ≤ t and reject if γ + R > t. In between,
use the [exact cut and merge criterion](geometry.md). The fast bound alone
cannot decide all families.

## Why the factor three matters

[Sharpness.lean](../InformationInheritance/Sharpness.lean) verifies the exact
radius, optimal margin and endpoint failure for this entire family. For 0 ≤ δ ≤ t/3 add ε to every entry of the residual matrix

    t−δ    0    δ    0
      0  t−δ    0    δ
      0    0    t    0
      0    0    0    t

Its radius is δ. Test the cut {0,3} against merging 0 and 1. The cut masses
after removing the common baseline are t−δ, δ, 0, t. For the first two rows
the TV distances are t−2δ and δ. For pairs 02, 03, 12, 13, 23 respectively,
the cut-minus-merge differences are 0, δ−t, δ−t, 0, 0. Hence the maximum
advantage here is t−3δ. Combined with the lower bound this gives equality.
In particular a universal improvement of the factor three is impossible.
At δ = t/3 this example has zero margin. This concerns a particular design
at a given radius, not a change in the minimum number of probes.

Run `python3 docs/check_geometry_bounds.py` to reproduce 39 rational checks
using both the reduced comparison and exhaustive partition enumeration.
