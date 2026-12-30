# Which probe matrices detect every failed comparison?

Fix n ≥ 2 states and a nonempty finite family of priors. Full column rank is
necessary. The following criterion decides completeness without a rank check.

## The verified reduction

[Geometry.lean](../InformationInheritance/Geometry.lean) proves
`tests_iff_cuts` for every separating divergence satisfying deterministic
data processing. For each pair x,y and each cut C containing x and excluding
y, some pair of probes must produce a strictly larger divergence after the
binary membership test for C than after merging just x and y.

Necessity follows because the binary test distinguishes the merged states.
Conversely, any failed comparison A ≰ B has states x,y separated by A and
merged by B. Let C be the states producing A(x). Testing C is a postprocessing
of A, while B is a postprocessing of the single merge. Data processing can
only make this reduced comparison harder. A witness for it works for A,B.
The same argument preserves a specified additive TV gap in `margin_iff_cuts`.

## Geometry of the row differences

For total variation, write d = p − q for two rows. For each cut and pair define

    gap(d,C,x,y) = |Σ_{z ∈ C} d_z|
                    − (Σ_{z ≠ x,y} |d_z| + |d_x + d_y|)/2.

The first term is the TV of the two binary laws. The second follows by
combining the two coordinates before taking half the L1 norm. Thus every
cut and pair specifies a region of directions where the gap is positive.
This region is a union of two open convex cones in the zero-sum subspace,
one for each sign of the cut sum. Each cone is given by strict linear
inequalities since the merged L1 norm is a maximum of linear forms.
Completeness means the row differences meet every such region. Spanning
the subspace alone does not imply this.

The exact guaranteed margin is the minimum over cut/merge tests of the
maximum gap over row pairs. Include identical rows so a failed test gives
zero. Complement symmetry leaves n(n−1)/2 times 2^(n−2) tests.
This procedure is exponential in the state count.

## Reproducible finite check

Run `python3 docs/probe_geometry.py`. The script uses rational arithmetic
and checks the formula against all partition comparisons on 80 generated
matrices with two through five states. Use exact fractions or rational
strings for inputs. The coordinate formula and Python implementation are
independent of the Lean verification of the reduction.

- The full-rank matrix with rows (1,1,8), (2,3,5), (3,4,3) divided by ten
  has zero margin. Testing membership in {0} against merging 0 and 1 fails.
- The three priors in [Separation.lean](../InformationInheritance/Separation.lean)
  have computed margin 5/8. The existing Lean theorem guarantees at least 1/2.

The criterion concerns fixed probes and exact population laws. It does not
assume that all pairwise comparisons share one witnessing pair of probes.

## Exact boundary for a finite number of probes

[Boundary.lean](../InformationInheritance/Boundary.lean) proves
`tests_iff_contrasts`. For each cut C separating x and y there must be a pair
of rows whose absolute contrast on C strictly exceeds the signed contrast on
every event F that contains both or neither of x,y. Complements supply both
signs. This is the event-based equivalent of the coordinate test above.

[Frontier.lean](../InformationInheritance/Frontier.lean) proves
`tests_iff_pattern` and `probe_frontier`. A pattern picks one **ordered** pair
of rows for every cut and merge. The order absorbs the sign of the cut
contrast. Write d for the first row minus the second and d(E) for its sum
on E. A fixed pattern imposes finitely many linear inequalities

    d(C) − d(F) > 0.

The same ordered pair must work for every compatible F for that challenge.
Completeness holds exactly on the union of these open regions.

For a finite matrix in a convex domain of admissible priors, the relative
frontier consists exactly of matrices satisfying both conditions below.

1. The matrix is incomplete.
2. Some pattern satisfies all weak inequalities at this matrix and satisfies
   all strict inequalities at another admissible matrix.

The Lean theorem states the continuity and interpolation hypotheses explicitly.
For a matrix simplex with a fixed floor they follow by coordinate continuity
of finite sums and the path (1−t)P + tQ for 0 < t < 1. This specialization
is explained here, not separately instantiated in Lean. The frontier is
relative to admissible designs. The theorem does not assert that nonlinear
restrictions on admissible matrices allow this interpolation.

**Why feasibility matters.** Along that path, every weak inequality becomes
strict for positive t if the same pattern works strictly at Q. Conversely,
there are only finitely many patterns, so closure distributes over their
union. Empty strict regions contribute nothing. Dropping the feasibility
check could admit impossible patterns, including choosing identical rows
for every comparison.

**Two kinds of zero margin.** In the three-state full-rank example above,
the first two columns are both strictly increasing down the rows. This
persists under small perturbations. Combining these coordinates preserves
all pairwise TV distances, so there is a neighborhood of failures. By
contrast, the four-state [sharpness family](near-optimal.md) at δ = t/3
with t > 0 fails, yet smaller radii approach it through complete designs.
The examples' neighborhood interpretation is a mathematical consequence,
not a separate Lean theorem.

**Decision procedure.** For a failed design, enumerate patterns satisfying
the weak tests there. For each candidate maximize a common slack s over
admissible matrices Q subject to all its advantages being at least s.
On a finite closed simplex with a floor, positive optimal slack for any
pattern certifies a boundary point. Otherwise the point is an interior
failure. This is a finite linear-programming formulation for n ≥ 2.
The number of patterns can be very large. No efficiency claim is implied.
