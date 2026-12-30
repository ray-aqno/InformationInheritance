# Priority check on the direct design

**Finding.** The search identified exact overlap for the canonical rows and standard precedents for decomposing the matrix. I found no source in this search giving the [full region](region.md) under the same two objectives or the parameter choice that attains each point. This is a candidate contribution. Priority remains unconfirmed.

## Distinctions that matter

Fix m ≥ n ≥ 2 and a coordinate floor ε. Write t = 1 − nε. The radius equals 1 − (n−1)ε − minₓ maxᵢ Pᵢₓ. The margin minimizes, over failed deterministic refinements, the maximum difference of output TV distances evaluated on the **same pair** of rows. Both objectives are fixed before selecting the design. Repeated rows are allowed.

- [Crosier, *Mixture Experiments: Geometry and Pseudocomponents*](https://stat.cmu.edu/technometrics/80-89/VOL-26-03/v2603209.pdf) and the [NIST constrained mixture design formula](https://www.itl.nist.gov/div898/handbook/pri/section5/pri544.htm) establish the change of coordinates from a lower-bounded simplex to an ordinary simplex. For t > 0, write P = ε11ᵀ + tQ. Direct substitution scales both our radius and margin by t. Thus allowing ε is a rescaling of the unfloored region, with saturation handled separately.
- [Kairouz, Bonawitz and Ramage, §4](https://proceedings.mlr.press/v48/kairouz16.pdf#page=3) give the same square canonical matrix as k-ary randomized response when ε = 1/(exp(α)+n−1). This is the R = 0 endpoint. Their objective concerns local privacy and estimation. Our ε is a lower bound on row entries, not a log likelihood ratio.
- [Balle et al., §5](https://arxiv.org/pdf/1903.02837#page=19) decompose a family of laws into a maximal common component and individual residuals using coordinatewise minima. Our common component ε1 + (R−d)eᵧ is an instance of shared-mass decomposition. It need not be maximal, particularly in the binary case. Its cancellation from pairwise contrasts is elementary.
- [Kairouz, Oh and Viswanath, Theorem 6](https://kairouzp.github.io/jmlr_2014.pdf#page=13) maximize output TV for a given pair of input distributions subject to local privacy. That optimum does not evaluate one family's performance across every failed comparison of deterministic readings.
- [Saeidian et al., equation 5](https://arxiv.org/pdf/2105.01033#page=4) use the sum of column maxima in their maximal leakage constraint and expected Hamming distortion as utility. Our minimum of column maxima and refinement margin are different functionals even on square stochastic matrices.

## Recommended priority claim

Present the mathematical contribution as the joint range of two specified functionals and a direct attaining family. The construction combines a common component, identity and a deterministic map D. The targeted step is choosing D(x)=z, D(y)=x, D(i)=i elsewhere, with z=y only in the binary case, and tuning d=(t−R−M)/(min(n,3)−1). This simultaneously preserves the radius and makes one cut versus merge tight. Avoid claiming originality for the component mixture, the vertices, or a general privacy–utility bound.

The search covered constrained mixture design, simplex vertex coverage, randomized response, extremal local privacy, support restrictions, column maxima, maximal leakage, Hamming distortion and TV utility. It was a targeted web and primary-paper review. It cannot exclude unindexed work or equivalent objectives expressed in different coordinates.
