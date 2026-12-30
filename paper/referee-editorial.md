# Editorial referee report

**Material reviewed.** The December 2026 eight-page Typst review draft, its PDF, and the accompanying review archive. This report evaluates the version before the LaTeX revision.

**Recommendation.** Revise before submission. The rank argument and the direct construction are compact and readable. The paper's principal editorial risk is that readers may infer a lower bound on general experimental identification. The measured resource and the permitted comparison rule need a clearer operational motivation. I see no need for another application section or a larger theorem inventory.

## Highest-priority revisions

1. **Motivate the restriction before stating the minimum.** In the introduction, explain the following elementary decision problem. A hidden fair coin selects one of two input laws. A decision maker sees one reading and knows the induced laws. The maximum probability of guessing the selected law is (1 + TV)/2, since a decision region E gives success (1 + pA(E) − qA(E))/2. Hence M/2 is the worst guaranteed gain in optimal discrimination success, where one may select the best available pair for each failed comparison. This gives the chosen score meaning without claiming a finite-sample estimation result.

2. **Name each quantifier and resource.** The family is fixed before A and B. Both readings are evaluated on the same pair. The design's score ordering uses entrywise comparison in the indexed distance arrays. Free synthesis of new mixtures, adaptive tests, and arbitrary decoding of numerical laws are outside the model. Retain the one-prior powers-of-two example. State that the result counts m rows, even though up to m(m−1)/2 scores may be needed. If a reader has exact laws for all rows and can linearly combine them without restriction, that is a different problem.

3. **Make the abstract self-contained.** Define R as the maximum distance from a floor-constrained simplex vertex to the nearest probe, and M as the minimum over failed refinements of the largest same-pair TV advantage. Include 0 ≤ ε ≤ 1/n and repeated rows. Promote the sharp dimension-dependent region to the central claim. The formula's statement uses m ≥ n, whereas the rank lower bound has no prior restriction on m.

4. **Separate verification from supporting insights.** Keep the oscillation estimate and hull comparison clearly designated as analytical arguments. In the verification table, distinguish the Lean lower bound 1/2 from the computed exact value 5/8 in Section 4. Name the scripts supplying those values. Link the main results to their fully qualified Lean names and give a stable artifact identifier at release. A reader should be able to find the relevant sources without inferring file names from namespace abbreviations.

## Local improvements

- Section 2 should explicitly define the deterministic matrix A by its state-to-reading indicators, and indicate that A ≼ B means B distinguishes every pair distinguished by A. Use a visually unambiguous negated symbol in the LaTeX version.
- In Section 4, define the equality-only rule before contrasting it with numerical testing. The failing comparison in the example is the identity against merging the first two states. The exact enumeration comprises six cut–merge challenges on three states. A short table of the six maximizing gaps or a reproducible command would suffice.
- In Sections 5–6, label both diagram axes with their units and mark the vertical endpoint 1. Increase tick-label sizes and distinguish the two envelopes in monochrome. The original PDF devotes a full page to each short section, creating substantial empty space. Let the LaTeX typesetter balance page breaks while keeping the theorem and its proof adjacent.
- Define the overlap identity TV(p,q) = 1 − Σ min(pᵢ,qᵢ) where the 3R estimate uses it. Explicitly mention that t = 0 gives only the origin, which is outside the normalized plot.
- A table of both four-row families in Section 7 would make the identical-hull contrast easier to verify. Specify that the hull calculation fixes the same ε, and the witness pair must belong to the supplied family.
- Use cross-referenced theorem and equation labels. Include publication metadata for cited versions where available. Retain anonymous review status until the venue and authorship have been chosen.

## Reproducibility check

The archive's PDF, Typst source, Lean modules, and Python scripts matched the reviewed files byte for byte. From a fresh extraction I ran the three commands in the paper README. The scripts reproduced 80 comparisons with exhaustive enumeration, the margins 0 and 5/8, the equal-radius margins 0 and 1/4, and 272 checks of the direct construction. I did not independently install Lean or rebuild Mathlib for this editorial pass.

The scripts use Python assertions, so run them without optimization. Label the 272 checks as test cases rather than distinct designs, since saturation repeats examples. Refresh the archive after revision and check its contents against the version actually sent to reviewers.
