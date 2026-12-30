# Novelty assessment after the numerical extension

**Decision.** The best current case is a short machine-checked study of fixed test families for deterministic partition refinement. The review found no basis for claiming a new general theory of probability. The later [rank theorem](margins.md) resolves the margin question. Its novelty requires a separate review.

## What survives comparison with prior work

| Claim | Closest overlap | Assessment |
|---|---|---|
| [Equality tests on a restricted family](../InformationInheritance/Priors.lean) | [Malacaria](https://arxiv.org/pdf/1101.3453) varies priors for guessing and entropy. [Partition learning](https://arxiv.org/abs/2305.13402) counts pair queries. | Most specific existing candidate. We count priors whose pairwise output equalities recover every refinement. No direct match located. The necessity proof uses a single merge. |
| [Divergence representation](../InformationInheritance/Divergence.lean) | [Makur and Polyanskiy](https://arxiv.org/pdf/1609.06877) compare channels via output divergences. | For deterministic maps, factorization and point masses give the result immediately. Use as a lemma. |
| [Symmetric family](../InformationInheritance/Symmetry.lean) | [Multiset enumeration](https://dlmf.nist.gov/26.16) bounds any nonconstant orbit below by n. | The equivalence with having one nonuniform member is a useful synthesis. The count follows from symmetry even before choosing a divergence. |
| [Sharp variation gap](../InformationInheritance/Variation.lean) | [Kairouz et al., equations 4–5](https://proceedings.mlr.press/v48/kairouz16.pdf#page=3) give the same rows. [Polyanskiy and Wu, equation 7](https://arxiv.org/pdf/1508.06025#page=5) describe the contraction coefficient. | The application uses a single family to witness every failed comparison. The probes and diameter have classical explanations. |
| Lean artifact | Public Mathlib documents [total variation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Measure/TotalVariation/Basic.html), [KL data processing](https://leanprover-community.github.io/mathlib4_docs/Mathlib/InformationTheory/KullbackLeibler/DataProcessing.html) and [risk increase](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Decision/Risk/RiskIncrease.html). | The library pages describe adjacent machinery, not necessarily APIs in the pinned version. We found no exact end-to-end mechanization. Avoid a first-formalization claim. |

## Distinguish three questions

1. One family for **every** admissible score reduces to equality tests. Include the score that is zero for identical laws and one otherwise. The converse is already proved by `Universal.tests`.
2. For **one fixed score** and a permutation-closed family, `symmetric_tests_iff` settles the finite nontrivial case.
3. For **total variation without symmetry**, distinguish mere detection from detection with a guaranteed gap. The existing minimum proof does not cover this setting.

## Subsequent verification

The [margin results](margins.md) now supersede the half-gap threshold in the
original review below. Lean verifies the bound for every positive feasible margin,
stability, optimality and a concrete three-state separation. The general
cyclic perturbation argument below remains informal.

## Original research suggestions

The following deductions are informal. They have not been verified in Lean or established as original. Fix n ≥ 2, a mass floor ε ≥ 0 and t = 1 − nε > 0. Every prior is ε on each state plus a nonnegative residual of total mass t. For a fixed family F, require that for every failed comparison A ≰ B there exist p,q in F with

    TV(A_*p,A_*q) − TV(B_*p,B_*q) ≥ γ.

**If t/2 < γ ≤ t, the minimum is n without any symmetry assumption.** Take A to be the identity and B to merge just x,y. Put d = p − q. The gap is exactly

    (|dₓ| + |dᵧ| − |dₓ+dᵧ|)/2.

A positive gap requires opposite signs. Its value is the smaller absolute difference. Orient the pair so p has at least γ excess at x and q at least γ excess at y. Each state therefore needs a prior with at least γ residual mass there. No prior can do that at two states when 2γ > t. The verified canonical family attains t and supplies the upper bound.

**Near-optimal families must approximate the canonical probes.** The prior assigned to x lies within TV distance t−γ of the canonical probe at x, since the latter puts all residual mass at x. At γ = t this forces every canonical probe to be present. Thus the canonical set is the unique inclusion-minimal optimum. Larger optimal families can include arbitrary extra priors respecting the floor.

**Exact transfers are unnecessary for TV detection.** For n ≥ 3 and γ < t, mix each canonical probe with a small positive weight δ of the next canonical probe in a cyclic ordering. For 0 < δ < 1/2 the residual weights at the selected and next coordinates are distinct. Any two different rows disagree at three or more coordinates, so no exact transfer remains. Each row moves by δt in TV. By `tv_stability`, the gap falls by at most 4δt across the two observations. Choosing 4δt < t−γ preserves the desired gap. This also separates fixed-TV testing from equality testing.

**Resolved after this review.** The minimum stays n for every positive feasible gap by a full-rank obstruction. Count distinct priors, not pair queries, simulated samples or numerical encodings of entire output laws.

## Search scope

Three independent searches covered [permutation symmetry](novelty-symmetry.md), [channel comparisons](novelty-divergence.md) and [variation](novelty-variation.md). Additional searches checked public Lean libraries, quantitative information flow mechanizations, randomized response, extremal channel designs and reverse contraction bounds. The search was targeted, without an exhaustive citation graph or a systematic review protocol. In particular, the margin argument was developed during synthesis and requires its own priority check.
