# How novel is the sharp total variation gap?

**Finding.** The margin and the probes have close classical antecedents. The simultaneous guarantee over failed deterministic comparisons is a useful formulation and an elementary consequence. Targeted searches on randomized response, contraction coefficients, contamination and refinement did not establish priority for that formulation.

## Direct overlaps

- [Kairouz, Bonawitz and Ramage (2016), §4, equations 4–5](https://proceedings.mlr.press/v48/kairouz16.pdf#page=3) give the same matrix as k-ary randomized response. For n states and privacy parameter α take ε = 1/(exp(α)+n−1). Each row puts ε everywhere and an additional 1−nε at its index. This covers 0 < ε ≤ 1/n. At ε = 0 the probes become point masses. Here a row serves as an input prior. Their optimization problem concerns estimation under local privacy, a different objective.
- [Polyanskiy and Wu, equation 7](https://arxiv.org/pdf/1508.06025#page=5) give Dobrushin's characterization of the total variation contraction coefficient by maximal distance between channel rows. Any two rows with the floor share at least nε total mass. Therefore the coefficient is at most 1−nε.
- The same simplex is a [Huber contamination neighborhood as defined by Chen, Gao and Ren](https://arxiv.org/abs/1511.04144) with fixed center the uniform law U and contamination proportion t = 1−nε. Each feasible law is (1−t)U + tR with R arbitrary. This parametrization directly explains both the diameter and saturation.

## What the Lean statement contributes

[Variation.lean](../InformationInheritance/Variation.lean) verifies a simultaneous witness guarantee. Here is our deduction from the row formula. For row pₓ and deterministic observation A the output law equals (1−t)A_*U + tδ_{A(x)}. Consequently the distance between two output laws is t if A separates x,y and zero otherwise. A failed comparison supplies x,y separated by A and merged by B. The same n rows therefore work for all comparisons, although the witnessing pair varies. This is a population result. It gives no sample complexity or minimax estimation guarantee.

## One sharper question within scope

The following proof sketch is **not** part of the Lean verification. Suppose n ≥ 2 and 0 ≤ ε < 1/n. Require a fixed family to attain the maximum gap TV(A_*p,A_*q) − TV(B_*p,B_*q) = t for every failed comparison. The family must contain every canonical probe, even without permutation closure. Take A to reveal the state and B to merge only x,y. Equality forces zero distance under B and distance t under A. Thus p,q agree outside x,y and transfer all residual mass t between these two states. Each is necessarily the floor plus t on one of the two states. Varying the pair forces all probes. Conversely the verified witnesses suffice. This identifies the unique inclusion-minimal optimal family. It is a potential corollary with unverified originality. The requirement of attaining the largest possible gap is stronger than recovering order from arbitrary positive gaps.
