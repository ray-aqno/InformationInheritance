# Symmetric probes and restricted tests

**Verdict.** The exact combination of hypotheses in [Priors](../InformationInheritance/Priors.lean), [Symmetry](../InformationInheritance/Symmetry.lean) and [Divergence](../InformationInheritance/Divergence.lean) did not surface in this targeted search. The lower bound under permutation closure follows from classical counting alone once a nonconstant prior is necessary. Its independent mathematical novelty is weak.

## What the literature already gives

- [Malacaria, Theorems 2–3](https://arxiv.org/pdf/1101.3453#page=11) characterizes the deterministic information order using guessing and entropy comparisons across priors. Failed refinement is exposed by choosing a prior concentrated on a block. Here the test compares two pushed-forward distributions from a fixed family. The distinction is the family and response model.
- [NIST DLMF §26.16](https://dlmf.nist.gov/26.16) gives the number of distinct permutations of a multiset. Applied to coordinate masses of multiplicities m₁,…,mₖ, the orbit has n! / ∏ mᵢ! elements. If k ≥ 2, choosing a mass class of size r already yields at least binomial(n,r) ≥ n vectors. Equality requires multiplicities 1 and n−1. This last classification is our deduction. It permits the exceptional mass to be smaller or larger. One template accounts for the entire minimum orbit.
- [Error-Tolerant Exact Query Learning of Finite Set Partitions with Same-Cluster Oracle, §3](https://arxiv.org/pdf/2305.13402#page=10) studies the cost of asking whether two points share a block. A pair of priors differing only by a transfer between those points realizes precisely such a query via equality of output laws. The resources differ. A family of n priors can furnish n choose 2 pair comparisons. Query lower bounds cannot simply be quoted as prior lower bounds.

## What remains specific to this work

For unrestricted equality tests, necessity follows by comparing the identity with the partition merging just one pair. For symmetric numerical tests, a nonconstant orbit gives every transfer by placing unequal masses on a designated pair and swapping them. Separation and data processing complete the proof. Neither argument justifies a claim about arbitrary numerical decoding. A family containing the whole orbit of a powers-of-two encoding satisfies closure.

## A sharper target already suggested by the Lean results

**Informal deduction, unverified for priority.** Fix n ≥ 2 and nε < 1. Require all priors to have mass at least ε in every coordinate. For each failed comparison A ≤ B, demand some pair with TV(A laws) − TV(B laws) = 1−nε. This is the strongest possible uniform guarantee by [tv_ceiling](../InformationInheritance/Variation.lean). Then the family must contain every canonical probe giving ε everywhere plus all remaining mass at one state.

Indeed, take A to reveal the state and B to merge only x,y. The ceiling forces equal B laws and maximal input variation. The priors coincide outside x,y. Their distance is the absolute difference of their masses at x. Achieving 1−nε forces those masses to be ε and 1−(n−1)ε. By normalization and the shared outside coordinates, the two priors are exactly the probes at x and y. Vary the pair. Conversely, the existing sharp_gap gives sufficiency. This isolates a minimum and unique optimal family without any permutation requirement, under the stronger performance objective. It does not prove such necessity for merely detecting a positive gap.

## Search limits

Targeted web and paper queries covered permutation orbits, multiset counts, restricted priors in quantitative information flow, deterministic channel refinement, and same-cluster partition learning. These searches do not establish priority or exclude an equivalent result in different terminology.
