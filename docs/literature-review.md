# Which priors suffice to compare deterministic observations?

**Editorial recommendation.** Center a short formalization paper on restricted families of priors. The [Lean development](../InformationInheritance/Priors.lean) verifies the restricted criterion, lower bound and a full-support construction. Publication priority remains unresolved.

## What the review changes

| Topic | Evidence | Role in a paper |
|---|---|---|
| Information lattice and factorization | [Hunt, Sands and Stucki, §2.1, Proposition 1](https://research.chalmers.se/publication/534365/file/534365_Fulltext.pdf#page=7) gives the central equivalence. | Cite and mechanize. |
| Probability tests | [Malacaria](https://arxiv.org/abs/1101.3453) compares partitions across priors via quantitative measures. [Rothenberg](https://pages.stern.nyu.edu/~dbackus/Identification/id/Rothenberg_id_Econometrica_71.pdf) frames identifiability through observational equivalence. | Explain why equality of two output laws is the particular test here. |
| Statistical experiments | [Bertschinger and Rauh, Theorem 4](https://arxiv.org/pdf/1401.3146) treats simulation and decision dominance. | Keep deterministic observations explicit. Identifying a prior from a noisy channel's output law does not give a decoder for a single reading. |
| Dynamics | [Kemeny and Snell, Theorem 6.3.2](https://math.pku.edu.cn/teachers/yaoy/Fall2011/Kemeny-Snell_Chapter6.3-4.pdf#page=2) covers finite strong lumpability. | Use autonomy as one application. The all-prior deterministic criterion is classical. |

## Main result

Fix n ≥ 2 states and a family F of input probability distributions chosen before seeing the observations. For each deterministic observation A, retain only the equivalence relation on F defined by equality of output laws. Write it as E(A). We ask when, simultaneously for all A and B,

    A factors through B on attainable readings  ↔  E(B) ⊆ E(A).

The [existing Lean theorem](../InformationInheritance/Probability.lean) allows all discrete priors. Restricting the family changes the reverse implication.

**Criterion.** The equivalence holds exactly when for every pair x ≠ y there are distinct p,q in F equal everywhere outside {x,y}.

**Proof.** For necessity, let B merge only x,y and let A reveal the state. Factorization fails, so some distinct p,q agree after B. Every other state remains individually observable and hence receives equal mass under p and q. For sufficiency, a failed factorization supplies two states merged by B and separated by A. The corresponding priors transfer a nonzero mass between exactly those states. It cancels under B and is visible under A. Successful factorization always preserves equality of laws by postprocessing.

**Sharp size.** A pair of priors can witness at most one unordered state pair. A family of m priors therefore requires m choose 2 ≥ n choose 2, so m ≥ n. Equality is attainable even with full support. For a common positive baseline r and 0 < t < 1 use pₓ = (1−t)r + tδₓ for every state x.

**Precision under a lower bound on mass ([verified in Lean](../InformationInheritance/Variation.lean)).** If every state must have mass at least ε with 0 < ε < 1/n, the largest possible guaranteed total variation separation for a failed comparison is 1−nε. Every prior shares the same ε mass per state, so only the remaining mass can contribute to the distance, even after applying A. The construction with uniform r and t = 1−nε attains this bound for every failed comparison while the B laws agree exactly. This is an exact population calculation. Sampling error would need a separate analysis.

**Why the observation model matters.** If numerical probabilities are accessible, a single prior proportional to distinct powers of two encodes each output fiber by its mass. The lower bound counts priors in the equality-only comparison model. It counts neither samples nor individual pairwise queries.

**Application to scale.** Take B to be the current reading and A the next reading after a fixed deterministic update. The same test family then detects whether the next reading factors through the current one, for every update and scale. This connects the proposed paper to dynamics without introducing a stochastic process or deriving a preferred physical prior.

## Subsequent structural extension

[The numerical theorem](../InformationInheritance/Divergence.lean) retains the
minimum under closure of the family under all state permutations and pairwise
comparison by a separating score satisfying deterministic data processing.
A single nonuniform member is necessary and sufficient under closure.
This additional hypothesis does substantial work. The result does not extend
the minimum to unrestricted numerical decoding. The earlier search did not
establish priority for this extension.

## Evidence and publication decision

Run `python3 docs/check_priors.py` from the repository root. It checks every partition comparison for every family of priors with half-integer probabilities on two through four states. All 1,096 families matched the criterion and the minimum sizes were 2, 3 and 4. This finite check is independent of the proof sketch.

Three parallel reviews covered [information orders](review-orders.md), [statistics](review-statistics.md) and [dynamics](review-dynamics.md). Additional searches targeted theorem-prover libraries, full-support prior tests, partition identification, and channel refinement. These targeted web and paper searches did not locate the exact restricted-family characterization. Terminology and indexing vary. No exhaustive citation search or priority claim is implied.

Before submission, follow citations on separating families of distributions and partition learning, checking which responses each model reveals. If an equivalent result surfaces, cite it and assess the artifact as a formalization contribution. The elementary size bound alone is a thin basis for a standalone theory paper. Keep continuous measures, noisy experiments and claims about universal conservation outside this manuscript.
