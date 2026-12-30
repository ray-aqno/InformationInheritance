# Independent audit of the geometric results

**Verdict.** The cut reduction, contrast signs and frontier quantifiers agree with the Lean definitions. No mathematical counterexample to the stated results surfaced. The strongest overlap is with established order theory. Cite it explicitly. The better candidate for a contribution is the number and geometry of priors needed to generate the comparison maps.

## Direct order-theoretic antecedent

[Nathan Reading, §3, Proposition 3.4 and proof](https://arxiv.org/pdf/math/0305336#page=8) establishes that a finite poset embeds by monotone scalar coordinates precisely when they collectively reverse all subcritical pairs. Its maps to natural numbers allow ties. Any finite set of attained scores in a chain can be ranked without changing strict comparisons.

Here is the specialization. In the order with more distinctions higher, a binary cut is an atom and a single merge is a coatom. A cut that splits the merged states lies outside the down-set of that merge. The only strict predecessor of the cut is bottom and the only strict successor of the merge is top. Thus this pair is subcritical. Conversely, given a failed comparison A ≰ B, select two states distinguished by A and confused by B. A single fiber of A gives a cut below A, and merging only the selected pair gives a coatom above B. If the original pair was subcritical, both replacements must have been equalities. This includes two states, when the pair itself is comparable.

For fixed priors p,q each monotone coordinate is the score comparing their output laws. This recovers the finite version of [tests_iff_cuts](../InformationInheritance/Geometry.lean). Monotonicity directly preserves a specified positive gap in the reduction. Reading counts unrestricted coordinates. Here m priors generate up to m(m−1)/2 distinct unordered comparisons for TV, with strong dependencies among them. A lower bound on priors is a different statement. The Lean cut proof also avoids requiring finite states.

## Channel geometry and feasibility

[Bertschinger and Rauh, §2](https://arxiv.org/pdf/1401.3146#page=4) define the channel zonotope as the channel image of a cube. A useful interpretation follows immediately. For deterministic A the zonotope consists of all functions into [0,1] constant on its fibers. Its support function on d=p−q is the sum of positive block totals of d, equal to output TV. Refinement gives zonotope inclusion, and deterministic inclusion implies refinement by testing indicators of fibers. The finite probe problem asks when the restricted directions p−q suffice to detect every failed inclusion in this class. This deduction does not extend the equivalence to arbitrary noisy channels.

[Boundary.lean](../InformationInheritance/Boundary.lean) correctly allows signed contrasts against all compatible events because complements reverse their signs. [Frontier.lean](../InformationInheritance/Frontier.lean) chooses an ordered row pair once per challenge, before quantifying over compatible events. Interchanging these quantifiers would weaken the test.

The closure argument is elementary. Finite unions commute with closure. In each nonempty strict system, interpolating any weak solution toward a strict one gives strict solutions converging to it. Requiring a **common strictly feasible pattern** is indispensable. A diagonal row pair always meets weak inequalities, even for a design in the interior of failure. Maximizing common slack is a standard phase-I feasibility technique, as in [Boyd and Vandenberghe, §11.4.1](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf#page=593).

## Limits and checks before publication

- The Lean frontier is relative to the parameter space X under continuity and interpolation of every advantage. The finite simplex specialization is justified by the linear formulas but has no dedicated Lean instantiation. No claim about arbitrary nonlinear design spaces follows.
- The LP recipe in [geometry.md](geometry.md) presupposes a nonempty finite family, n ≥ 2 and a feasible floor. Exact algorithmic decisions require suitably represented inputs, for example rational entries. No LP solver or complexity guarantee is formalized. The Python checker evaluates the margin, not frontier membership.
- For a strict counterexample to treating zero margin as the boundary, take rows (1,1,8), (2,3,5), (3,4,3) divided by ten. Their determinant is −0.01. Both first columns increase strictly, an open condition. Merging them preserves every pairwise TV, so failure persists locally. The opposite case is the four-state sharpness path with t>0 at δ=t/3. Positive-gap designs converge to that failed endpoint.
- Separate the standard support-function and finite closure steps from the finite-family results in the paper. Searches on subcritical pairs, order dimension of partition lattices, zonotope comparisons and strict feasibility cannot establish priority for the latter.
