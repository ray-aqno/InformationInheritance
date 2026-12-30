# Independent review of rank, minimum size and separation

**Verdict.** No mathematical defect found in the stated finite deterministic TV theorems. The strongest candidate for a paper is the necessity of full column rank for a fixed family whose pairwise TV comparisons reflect the entire deterministic refinement order. The minimum follows readily once this obstruction is proved. Priority is unconfirmed.

## Exact claim and checks

[Tests](../InformationInheritance/Divergence.lean) compares **all** pairs of rows separately for each pair of deterministic maps. To refute a false refinement, one pair of rows must give a strict TV advantage. Different comparisons may use different rows. [Rank.lean](../InformationInheritance/Rank.lean) proves injectivity of the map from arbitrary real functions on states to their expected values across the rows. For a finite matrix this is full column rank. No assumption of permutation symmetry, support floor or positive uniform gap enters that lower bound. The upper bound in `minimum_positive_margin` uses the floor and feasibility assumptions.

An independent derivation gives a useful quantitative check. Let P have at least one row and n ≥ 2 columns. Write osc(v) for maximum minus minimum. Normalize any nonconstant v to oscillation one and minimum zero. Choose x at its maximum and y at its minimum. Map A reports membership in {x}, and B merges just x and y. The function v − 1_{x} lies in [0,1] and factors through B. For rows p,q,

    TV(Ap,Aq) = |p(x) − q(x)| ≤ |(p−q)·v| + TV(Bp,Bq).

Since A fails to refine in the direction A ≤ B, this gives a bound on the guaranteed margin M.

    M(P) ≤ inf { osc(Pv) : osc(v) = 1 }.

A null vector for P must be nonconstant since row sums are one. It would therefore hide this failure, proving necessity. For canonical rows P = ε11ᵀ + tI the right side equals t, which agrees with the proved optimum. The quantitative inequality is an informal deduction. Lean proves the zero-oscillation obstruction needed for rank. The empty family is separately excluded by `Tests.nonuniform`.

### Counterexamples and qualifications

- The full-rank matrix with rows (1,1,8), (2,3,5), (3,4,3) divided by ten has determinant −1/100. Merging the first two columns preserves all pair distances because their changes have the same sign. TV completeness fails, even throughout a relative neighborhood with both columns strictly increasing. The minimum-gain bound above can therefore be strict.
- The [separation example](../InformationInheritance/Separation.lean) has rows (30,5,5), (4,32,4), (4,4,32) divided by forty and determinant 91/200. Distinct third coordinates prevent any equality witness against merging the first two states. Lean proves TV margin at least 1/2. I checked both matrices using exact rational arithmetic and both routines in [probe_geometry.py](probe_geometry.py). The margins were 0 and 5/8, respectively. Both Lean modules also passed direct checks with Lake.
- At zero requested margin the weak inequality in `Margin` allows repeated rows. Exact detection in `Tests` remains strict on failures. A collapse to one state and a saturated floor are outside the positive-gap minimum theorem.
- One prior with distinct binary-place weights can encode a partition if exact output masses can be arbitrarily decoded. Counting priors for the specified pairwise comparisons yields no lower bound on unrestricted identification, samples, computation or adaptive queries.

## Prior art and novelty

- [Bertschinger and Rauh, §2](https://arxiv.org/pdf/1401.3146#page=4) provide the most relevant geometric comparison. For a deterministic channel matrix A, its zonotope is A[0,1]^k. The support function in a row-difference direction d = p−q is exactly the TV between the two output laws, since d sums to zero. Testing a finite matrix therefore restricts the support comparisons to a particular finite set of directions. Do not claim novelty for zonotope comparison itself.
- [Gaubert and Qu, introduction and §2](https://www.cmap.polytechnique.fr/~gaubert/PAPERS/GaubertQuIEOTD14QuFinal.pdf) connect total variation to oscillation seminorms through the Dobrushin contraction coefficient. That coefficient involves maximum contraction ratios. The minimum gain above uses the opposite extremum.
- [Malacaria, Theorem 1](https://arxiv.org/pdf/1101.3453#page=9) recovers deterministic partition order via guessing criteria varying the prior. This provides a clear precedent for recovering an order with witnesses. The finite family and pairwise TV response model are the distinguishing hypotheses here.

Targeted searches for full rank, TV comparison, partition refinement, binary decisions, Blackwell comparison, zonotopes and oscillation did not locate the exact finite-family rank implication. Search terminology remains a limitation. Before claiming priority, check equivalent formulations as finite sets of support directions determining order on partition zonotopes and as lower bounds on distinguishing probes.
