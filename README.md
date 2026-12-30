# InformationInheritance

Unpublished, AI-assisted undergraduate project. Human review and novelty are unconfirmed.

[Current manuscript](paper/revised.pdf) · [LaTeX](paper/revised.tex) · [Build and review notes](paper/referee-summary.md)

**Research hypothesis (unproved).** Probability may characterize the relationship
between information and its accessibility rather than information itself.
This repository starts with deterministic observations. The results below
neither assume nor establish the hypothesis.

## Complete attainable region

[Region.lean](InformationInheritance/Region.lean) proves the exact range
of covering radii and total variation margins for m ≥ n ≥ 2 with repeated
probes allowed. For t = 1 − nε the range is 0 ≤ R ≤ t and
max(0, t − min(n,3)R) ≤ M ≤ t − R.
The [proof guide](docs/region.md) gives an explicit design for every point.

## Foundations

[Basic.lean](InformationInheritance/Basic.lean) models a state space
as any type `S`. An observation bundles an output type and a function from
states to readings. Different observations may use different output types.

- `indistinguishability_equivalence` uses Mathlib's `Setoid.ker` to group
  states with equal readings.
- `kernel_le_post` and `lossless_iff` show that further processing can merge
  classes. It preserves all distinctions exactly when it is injective on
  the range of the original observation.
- `unique_state_iff` characterizes unique recovery on attainable readings
  by equality of the kernel with the diagonal relation. This includes empty
  state spaces. `decoder_iff` characterizes total recovery by injectivity
  when the state space is nonempty. A decoder needs a value even for impossible
  readings, which can prevent total recovery for an empty system.
- `access_eq_iff` identifies observations with equal kernels.
  `Access.partition_injective` lets us transfer the reverse inclusion order
  on kernels to a partial order on these classes. By `access_le_iff`,
  higher classes distinguish more state pairs. `access_post_le` expresses
  monotonic loss in this order.

For example, on pairs of bits, observing the first bit and observing its
negation give the same class. Observing the second bit alone is incomparable
with either. Observing the full pair lies above all three.

## Recovery and representation

[Inheritance.lean](InformationInheritance/Inheritance.lean) treats a property
as any function from states to values. An observation inherits the property
when a decoder on attainable readings recovers its value for every state.

- `inherits_iff` characterizes recovery by constancy on each observation
  class. `access_le_iff_factors` applies this to another observation's readings.
  The decoder need not handle impossible readings, even for empty state spaces.
- `inherits_of_access_le` transfers recovery to more informative observations.
  `Inherits.before_post` rules out recovering a lost property by further processing.
  `inherits_post_iff` gives the exact preservation test for a known decoder.
- `kernel_joint` and `joint_le_iff` show that pairing observations intersects
  their kernels and gives their least upper bound in the accessibility order.
  For example, neither bit alone determines whether two bits agree. Their
  joint reading does. Keeping only the agreement bit loses the individual
  bits while preserving the agreement property.
- `partitionIso` gives a deterministic representation theorem. When state
  and output types use the same universe, accessibility classes correspond
  exactly to equivalence relations ordered by reverse inclusion. The inverse
  sends a relation to the observation reporting each state's equivalence class.

This representation specifies which states an observer can distinguish.
It assigns no weights to states. Which additional assumptions would determine
a probability measure remains open in this project.

## Lattice, dynamics and physical scale

[Dynamics.lean](InformationInheritance/Dynamics.lean) transports the complete
lattice of partitions to accessibility classes in the same universe as the
states. Arbitrary joins combine distinctions. The meet captures properties
recoverable separately from each source. The top separates every state pair
and the bottom separates none. A redundant reading leaves the join unchanged.

For a pipeline, strict loss means two attainable readings merge. If every
stage is recoverable from its predecessor, access decreases weakly and equal
endpoint access forces conservation throughout the interval.

For evolving physical states, this pipeline assumption needs justification.
Given a state transition `T` and a scale `a`, `autonomous_iff` characterizes
when the next reading is a function of the current reading alone. For example,
swapping two bits is reversible, yet observing only the first bit cannot
predict its next value. Global reversibility alone does not give autonomy
at that scale. The results apply to any modeled state space and make no
empirical claim about the universe or its boundaries.

## Discrete probabilistic representation

[Probability.lean](InformationInheritance/Probability.lean) takes a Mathlib
probability mass function as input. Each reading receives the sum of the
masses of all states producing it. Postprocessing pushes this law forward.

`access_le_iff_laws` proves that access to A is below access to B exactly
when every pair of state distributions agreeing on the B law also agrees on
the A law. A decoder proves one direction. Point masses prove the converse.
Consequently, strict coarsening loses some distributional distinction, and
the observed law identifies every input law exactly at maximal access.

This theorem quantifies over all discrete priors. It does not derive a prior
from the lattice, cover continuous distributions in general, or establish
a physical conservation principle.

## Minimum families of priors

[Priors.lean](InformationInheritance/Priors.lean) fixes a family of input
distributions before comparing deterministic observations. For each observation
we retain only which pairs of distributions give equal output laws.

- `universal_iff` proves that these comparisons recover the whole accessibility
  order on a finite system exactly when each pair of states admits two distinct
  priors agreeing everywhere outside that pair.
- `Universal.card_le` proves the lower bound for systems with at least two
  states. An ordered pair of priors transferring mass identifies its decreasing
  and increasing states uniquely. Thus m priors must satisfy m² ≥ n(n−1),
  which forces m ≥ n. Repeated priors are allowed.
- `boosted_pos`, `boosted_injective` and `boosted_universal` give n distinct
  full-support priors. Prior x assigns 2/(n+1) to x and 1/(n+1) elsewhere.
  `minimum_full_support` packages the exact minimum as an IsLeast theorem.

The bound counts input distributions. It makes no assertion about sample
complexity. If exact numerical masses are available, one prior with weights
proportional to distinct powers of two can encode the partition. With fewer
than two states, an empty test family already suffices.

## Structural assumptions and numerical tests

[Symmetry.lean](InformationInheritance/Symmetry.lean) separates two choices.
A single prior invariant under every permutation gives equal mass to every
state. Even exact output probabilities then cannot distinguish input
relabelings. Uniformity fails to commute with all surjections. Merging two
of three equiprobable states yields masses 2/3 and 1/3.

A permutation-closed family instead includes every relabeling of each member.
One nonuniform member suffices to generate transfers for every pair by
permuting the unequal coordinates and swapping them. This symmetry treats
labels equally across the family. It still permits individually encoded priors,
including the full orbit of a powers-of-two assignment.

[Divergence.lean](InformationInheritance/Divergence.lean) compares deterministic
observations A and B using the numerical inequality

    D(A_*p, A_*q) ≤ D(B_*p, B_*q)

for every ordered pair of test priors. The score must vanish exactly on equal
laws and be nonincreasing under deterministic maps. Reversible relabelings
then preserve it. With all discrete priors these inequalities characterize
accessibility. For a permutation-closed family on n ≥ 2 finite states,
they do so iff some member is nonuniform. The sharp minimum remains n even
with full support. This counts priors in the closed family, including all
relabelings. It does not count independent templates, samples or queries.
It does not cover arbitrary decoding of numerical laws. The lower bound
does not isolate a cost unique to divergence tests, since symmetry already
forces every nonuniform orbit to supply the transfers used in the proof.

[Variation.lean](InformationInheritance/Variation.lean) instantiates the score
with total variation on discrete laws. If each state has mass at least ε
and nε ≤ 1, no output distance exceeds 1 − nε. Give each state ε and put
the entire remainder on one selected state. For every failed comparison
two such probes give identical B laws and A distance exactly 1 − nε.
At saturation all admissible laws coincide. Below saturation these probes
recover the order. The triangle inequality and data processing bound the
change in observed distance by the sum of the two prior perturbations.
The bound concerns population laws and supplies no finite-sample guarantee.

## Robust comparison without symmetry

[Rank.lean](InformationInheritance/Rank.lean) proves that a fixed family
detecting every failed deterministic refinement by total variation must
have full column rank. Exactly n priors suffice for every positive feasible
margin, including the maximum 1 − nε. No symmetry assumption is needed.
See the [proof outline, stability results and grid checks](docs/margins.md)
for the model, a diagnostic for deficient probe sets and its limitations.

## Build

With Elan installed, run the following from the repository root.
Lean and Mathlib are pinned to v4.19.0.

```sh
lake exe cache get Mathlib.Data.Setoid.Basic Mathlib.Logic.Function.Basic Mathlib.Probability.ProbabilityMassFunction.Constructions Mathlib.LinearAlgebra.Dimension.Constructions Mathlib.LinearAlgebra.Dimension.Finite Mathlib.Tactic.Linarith
lake build
```

## Publication scope

See the [literature review and restricted-prior result](docs/literature-review.md) for prior work, proof sketches and limits on novelty claims.

See the [targeted novelty assessment](docs/novelty-assessment.md) for the numerical extension, its classical antecedents and the subsequent resolution of the margin question.

## Characterizing complete probe families

[The cut and merge criterion](docs/geometry.md) gives a necessary and sufficient test, with a rational checker for the exact total variation margin.

## Near-optimal geometry

[NearOptimal.lean](InformationInheritance/NearOptimal.lean) proves an exact
vertex-distance formula, a unique matching theorem and a sufficient margin
test using column maxima. The [bound and four-state example](docs/near-optimal.md)
explain when a single pass over the probe matrix suffices.

## Sharpness and the exact frontier

[Sharpness.lean](InformationInheritance/Sharpness.lean) proves the factor
three cannot be reduced universally. [Boundary.lean](InformationInheritance/Boundary.lean)
and [Frontier.lean](InformationInheritance/Frontier.lean) characterize complete
families by signed event contrasts and give the relative frontier criterion
under continuous interpolation. See [geometry](docs/geometry.md) for a
decision procedure and the distinction between boundary and interior failure.

## Pre-drafting review

The [mathematical and novelty review](docs/pre-drafting-review.md) records verification, prior work, scope limits and informal extensions. It supersedes the earlier novelty notes where proof status has changed.

## Final targeted priority check

[Final assessment](docs/final-priority.md) covers the full attainable region, rank obstruction, closest precedents and a finite-family example distinguishing the margin from convex-hull geometry.

## License

The Lean sources, Python scripts, build files and documentation are licensed
under the [Apache License 2.0](LICENSE), the license used by Mathlib.

The manuscript and review materials in [paper/](paper/) are excluded from that
license. All rights to them are reserved while the work is unpublished.
