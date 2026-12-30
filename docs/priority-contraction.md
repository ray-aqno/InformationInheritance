# Contraction, reverse processing and comparison of experiments

**Assessment.** The complete [attainable region](region.md) was not located in the targeted search. Its TV diameter and the use of postprocessing have strong precedent. What warrants a specific claim is the joint range of the vertex radius and the worst guaranteed additive advantage over failed deterministic refinements.

## Which optimization differs?

Write P for the matrix of priors. For a failed comparison A ≰ B put U = PA and V = PB, with observations represented by deterministic matrices. The statistic for this comparison is the largest **same-pair** difference TV(Uᵢ,Uⱼ) − TV(Vᵢ,Vⱼ). The margin minimizes this over failures.

- [Makur and Singh, p. 4, property 6](https://arxiv.org/pdf/2309.08475#page=4) give the Dobrushin row maximum and the Doeblin overlap bound. A common floor ε gives TV diameter at most 1−nε. Separately maximizing distances and then subtracting is insufficient. Take P and A to be identity on three states, and B to merge the first two. Both Dobrushin coefficients equal one, but the same-pair advantage is one on that merged pair.
- [Gaubert and Qu, §§1–2](https://www.cmap.polytechnique.fr/~gaubert/PAPERS/GaubertQuIEOTD14QuFinal.pdf) connect contraction to oscillation. The [rank review](audit-rank.md) derives a minimum oscillation gain upper bound for our margin. It does not follow that these two functionals coincide.
- [Reverse-type Data Processing Inequality, §§1, 4](https://arxiv.org/pdf/2411.19890) considers relative contraction and expansion ratios for channel pairs using quantum relative entropy. The quantification over inputs, divergence, and ratio differ from the fixed finite row set and additive TV advantage here.
- [Raginsky, §III.A, equation (3)](https://maxim.ece.illinois.edu/pubs/raginsky_ISIT11.pdf#page=2) defines deficiency by optimizing postprocessing to approximate a target channel uniformly. One direct comparison is possible. For any stochastic decoder T from V to U with maximum row TV error e, the triangle inequality and data processing give TV(Uᵢ,Uⱼ) ≤ 2e + TV(Vᵢ,Vⱼ). Thus twice the deficiency is at least the same-pair advantage. This deduction uses normalized TV as the row error, adjusting constants if a different convention is used. It provides an inequality, not an identification with deficiency.

## Publication scope

The theorem quantifies over all admissible designs for m ≥ n, permitting repeated probes, finite deterministic readings and population TV. The comparison uses one pair of priors per witness. These quantifiers should appear explicitly. No reviewed result above gives the complete two-coordinate range or directly constructs a design at each interior point. Searches covered stochastic matrix contraction, Dobrushin and Doeblin coefficients, reverse data processing, oscillation, and Le Cam comparison. This is a targeted literature check, not a certification of priority.
