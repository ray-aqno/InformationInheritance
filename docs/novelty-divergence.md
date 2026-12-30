# Divergence comparisons and deterministic observations

**Judgment.** Treat the unrestricted comparison as a useful general lemma in the formal development. Its proof is too short and too close to established comparison principles to carry a priority claim. The more specific question is which fixed families of priors retain the order.

## Closest antecedents

- [Makur and Polyanskiy, *Comparison of Channels*, Proposition 1 and Theorem 1](https://arxiv.org/pdf/1609.06877) give all-pairs output divergence comparisons for the less noisy order on finite channels, using KL and chi-squared divergence. Proposition 3 connects postprocessing to that order. These results cover stochastic channels for specific scores. The Lean statement allows arbitrary PMFs and any separating score obeying deterministic data processing, with deterministic observations. It does not imply that any two such scores induce the same ordering of noisy channels.
- [Malacaria, Theorem 1](https://arxiv.org/pdf/1101.3453#page=9) characterizes finite partition refinement by guessing success across priors and guess budgets. The converse picks a prior supported in a block witnessing failed refinement. This directly anticipates the witness strategy. Our statistic compares two output laws instead of guessing a secret under one prior.
- [Hunt, Sands and Stucki, §2.1, Proposition 1](https://research.chalmers.se/publication/534365/file/534365_Fulltext.pdf#page=7) supply the deterministic factorization needed for the forward implication. For the reverse implication a failed refinement gives two states distinguished by A and merged by B. Point masses have positive score after A and zero after B. This deduction requires no continuity or convexity.

## Which quantifiers matter?

[The Lean file](../InformationInheritance/Divergence.lean) fixes a score and a family. Its symmetric-family result already follows from availability of pair transfers in an orbit, which supply equality witnesses for every separating score.

A separate deduction, **not formalized here**, clarifies what happens without closure. Suppose one fixed family must work for *every* allowed score. Take the discrete score equal to zero on identical laws and one on unequal laws. It separates and cannot increase under deterministic maps. Its numerical comparison is exactly the implication that equal B laws force equal A laws. Conversely, `Universal.tests` supplies every allowed score from that implication. Hence simultaneous universality is precisely equality universality, even without permutation closure. The [pair-transfer characterization](../InformationInheritance/Priors.lean) then applies on finite systems.

This leaves a sharper question for a single specified score such as total variation with no symmetry assumption. Exact transfers are unnecessary here. Start with the full-support boosted family on n ≥ 3 states. Each failed comparison has a strict TV gap of 1/(n+1). Move each probe by TV less than 1/(4(n+1)). By [the stability estimate](../InformationInheritance/Variation.lean), the gap shrinks by less than 1/(n+1), so every failed comparison still has a witness. Generic perturbations avoid all equalities between different priors on any fixed coordinate, since finitely many proper hyperplanes cannot fill an open set of the product of simplex interiors. Such probes have no pair transfers. This informal deduction separates fixed-TV testing from equality testing. It leaves open the minimum **size** without symmetry.

## Search limits

Targeted searches combined less-noisy and degradation orders, divergence comparisons, deterministic channel orders, partition refinement, guessing, and full-support priors in quantitative information flow. No exact earlier statement for the permutation-closed restricted test model surfaced. The result above distinguishes proximity of the proof from identity of published statements. This search cannot establish priority.
