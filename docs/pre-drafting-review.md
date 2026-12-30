# Pre-drafting review of fixed-prior TV tests

**Subsequent verification.** The [complete region](region.md) is now proved in Lean by a direct construction. The original interpolation argument below was not needed. The review records the earlier proof status.

**Decision.** Proceed with a focused manuscript based on the rank obstruction and sharp coverage guarantee. Avoid priority claims pending external review. Three parallel AI reviews checked the mathematics, scope and closest literature. They are independent passes over the same repository and share its context. No external referee has reviewed the results.

## Defensible claim

Fix n ≥ 2 states. Choose m priors before seeing either deterministic observation. The only comparisons are pairwise total variations of exact output laws under those same priors. Different failures may use different pairs. The complete family must have full column rank. With a uniform lower bound ε on every entry and t = 1 − nε > 0, n priors suffice simultaneously for every gap in (0,t]. This counts rows, not experiments with sampled outputs, adaptive queries or arbitrary numerical decoding.

For a finite nonempty family, the directed radius R from the canonical vertices to the family bounds the guaranteed margin M between max(0,t−3R) and t−R. The four-state example establishes universal sharpness of three. Full rank does not imply completeness. In particular, zero margin does not imply singularity or membership in the topological frontier.

## Novelty triage

| Claim | Recommended treatment |
|---|---|
| Full rank for fixed pairwise TV tests | Lead candidate. [Rank review](audit-rank.md) reconstructs the proof by an observable with constant expectation. The targeted search did not find this exact implication. |
| Minimum n | State jointly with rank. The construction is closely related to [randomized response, equations 4–5](https://proceedings.mlr.press/v48/kairouz16.pdf#page=3). |
| Finite cuts versus merges | Cite [Reading, Proposition 3.4](https://arxiv.org/pdf/math/0305336#page=8). These are subcritical pairs of the finite information order. The distinguishing constraint is that a common family generates the scores. [Details](audit-frontier.md). |
| Total variation as a support function | Cite [Bertschinger and Rauh, §2](https://arxiv.org/pdf/1401.3146#page=4). A row difference selects one direction on a channel zonotope. The problem restricts the available directions. |
| Sharp coverage penalty | Second lead candidate. [Sharpness review](audit-sharpness.md) distinguishes the same-pair margin from an ordinary contraction coefficient and derives an informal extension. |
| Frontier | Useful geometric consequence of a finite union of strict linear systems. State continuity and interpolation. The simplex specialization and feasibility algorithm are explained mathematically, not separately machine-verified. |

## Verification and corrections

A fresh project build used a temporary copy of the sources, pinned toolchain and manifest, and the existing dependency checkout and cache. All 109 public theorem declarations were audited with Lean's axiom printer. Only standard Lean dependencies appeared. No proof bypass was found. The audit did not test a network-only installation.

The four existing Python checks passed, including 80 comparisons with exhaustive partition enumeration and 39 four-state sharpness checks. Grid counts are enumerations across denominators, not necessarily distinct designs across all runs. The [additional endpoint script](check_envelopes.py) reproduces 104 exact rational checks of the informal extension. These computations are consistency checks.

Earlier novelty notes are historical. The symmetry-free minimum and optimal-family containment have since been proved. The factor-three result is a uniform worst-case statement, not a claim that every family at radius t/3 fails. The guiding physical hypothesis is outside the results.

## Open publication decisions

- The [informal three-state construction and interpolation argument](audit-sharpness.md) suggest the entire attainable radius–margin region for m ≥ n allowing repetitions. The [minimum oscillation gain bound](audit-rank.md) is also informal. Neither belongs in a list of Lean theorems. Keep both out of the central claim unless verified and checked separately for priority.
- Use the induced-direction interpretation to seek an external reviewer familiar with statistical experiments and order embeddings. The reviewed sources and keyword searches cannot certify absence of equivalent prior work.
- The branch contained untracked project sources during review. Before distributing a reproducibility artifact, ensure those files and the manifest are included and run the build from the actual release snapshot.
