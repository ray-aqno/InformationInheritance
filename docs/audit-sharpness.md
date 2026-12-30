# Independent audit of margin, robustness and sharpness

**Subsequent verification.** The [complete region](region.md) is now proved in Lean by a direct construction. The original interpolation argument below was not needed. The review records the earlier proof status.

**Verdict.** I found no mathematical error in the factor-three theorem. Its most interesting feature is the different worst-case cost of perturbing the two observations. The four-state construction is sufficient for universal sharpness. The stronger description below is a new deduction in this review and has not been checked in Lean or established as novel.

## Scope and proof check

Assume n ≥ 2 states, m ≥ 1 fixed priors, common mass floor ε ≥ 0, t = 1 − nε > 0, and exact total variation (TV) of deterministic output laws. Allow repeated priors. Let M be the minimum over all failed comparisons of the maximum signed TV advantage over ordered probe pairs, including self-pairs. This minimum exists since a finite set has finitely many partitions, and self-pairs ensure M ≥ 0. Positive M is equivalent to detecting all failures here. The weak condition at zero is automatic.

Write a row as ε in each coordinate plus a residual vector of mass t. Its TV distance to vertex x is t minus the residual at x. Thus the directed covering radius R is t minus the smallest residual column maximum. This gives a short independent proof of [the two bounds](../InformationInheritance/NearOptimal.lean).

- For the upper bound choose the state with smallest column maximum. Compare its indicator with a constant. The largest available contrast at this state is at most t−R.
- For a failed comparison choose two states separated by A but merged by B. Pick rows with residual at least t−R at the corresponding states. On the A-fiber of the first state their residual probabilities are at least t−R and at most R. Under B they have common residual mass at least t−R, so their distance is at most R. Subtract to get t−3R.
- At M=t the necessary vertices must all occur, as [optimal_iff](../InformationInheritance/Margin.lean) asserts. Additional rows are allowed. Above M=t/2 the uniqueness claim requires exactly n rows and concerns assignments satisfying the stated concentration threshold.
- In [Four.sharp](../InformationInheritance/Sharpness.lean) the residual cut values for rows 0 through 3 are t−δ, δ, 0, t. The merged laws for rows 0 and 1 differ by δ. The advantage t−3δ for that pair dominates all others, whose advantages are nonpositive. This proves a worst-case coefficient, not failure for every design with R ≥ t/3.

## Stronger deduction for the paper

**For fixed n ≥ 2 and m ≥ n the entire attainable region is**

    0 ≤ R ≤ t,     max(0, t − min(n,3)R) ≤ M ≤ t − R.

Here are explicit residual matrices. Add the common ε back to each entry. Use exactly n rows, then duplicate rows as needed.

1. **Upper envelope.** Use row i equal to R e₁ + (t−R)eᵢ, numbering states from zero. The common component cancels. Every failed comparison has a separating pair attaining t−R, and the radius is R.
2. **Lower envelope for n ≥ 3 and R ≤ t/3.** Use rows (t−R,0,R), (R,t−R,0), (0,0,t), padded with zeros, then t eᵢ for i ≥ 3. The cut {0} against merging 0,1 gives advantage t−3R on pair 01, zero on 02, and R−t on 12. Pairs involving added states have nonpositive advantage. This establishes sharpness already for three states.
3. **Lower envelope for n = 2 and R ≤ t/2.** The sole nontrivial test gives the range of the first residual coordinate. With minimum l and maximum u, R = max(l,t−u), hence M = u−l ≥ t−2R. Rows (t−R,R), (R,t−R) attain equality.
4. **Zero-margin continuation.** At R₀ = t/min(n,3), mix the lower example with the matrix whose rows are all uniform residual t/n. Pairwise TV advantages scale together, so M stays zero. The radius sweeps the interval from R₀ to t(1−1/n), degenerate for n=2. For larger R repeat the row with its first n−1 coordinates t−R and the remaining coordinate t−(n−1)(t−R).
5. **No gaps in the strip.** For any fixed R all displayed endpoint designs have diagonal entries at least t−R and column zero bounded above by t−R. Interpolate entrywise from the lower to upper matrix. The diagonal and column conditions persist, hence the radius stays exactly R. M is continuous as a finite minimum of finite maxima of continuous functions. The intermediate value theorem supplies every value between the endpoints. Duplicating rows preserves these conclusions.

I checked 104 endpoint cases using the existing rational certificate at t=1 for n from 2 through 5 and R in {0,1/12,…,1}. The proof above, not this small check, supports the general claim. For m<n the rank theorem makes completeness impossible. The strip assertion does not cover that regime.

## Closest precedents located

- [NIST, constrained mixture designs](https://itl.nist.gov/div898/handbook/pri/section5/pri544.htm) describes the affine change from a lower-bounded simplex to ordinary mixture coordinates. [Kairouz, Bonawitz and Ramage, equations 4–5](https://proceedings.mlr.press/v48/kairouz16.pdf#page=3) give the same canonical rows as randomized response. Avoid claiming either construction independently.
- [Polyanskiy and Wu, equation 7](https://arxiv.org/pdf/1508.06025#page=5) identify the TV contraction coefficient via the most separated channel rows. The present objective maximizes a difference of two distances on the same pair before minimizing across failed comparisons. Subtracting two independently optimized coefficients would change the problem.
- [Rump, componentwise distance to singularity](https://www.tuhh.de/ti3/paper/rump/Ru97c.pdf) concerns matrix perturbations until invertibility is lost. The present R measures coverage of simplex vertices. In the three-state lower example at R=t/3 the residual matrix is triangular after a simultaneous row and column permutation and invertible. The common floor preserves rank because the residual row sums are t, and adding the floor changes the eigenvalue on constants from t to 1 while leaving the quotient action unchanged. Thus a zero-margin failure can occur away from singularity.

Searches targeted constrained mixture design, Dobrushin coefficients, contraction and comparison of channels, quantitative information flow and distance to singularity. I found no exact matching envelope in those searches. This is a focused overlap assessment, not a priority determination. In particular, the full strip was derived during this audit.
