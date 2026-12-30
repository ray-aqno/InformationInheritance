# Minimal and Robust Probe Families for Deterministic Information Orders

Review draft. Author names and affiliations have been left open. This draft makes no priority claim.

Compile from the project root with Typst 0.15.2, Libertinus Serif and Lato installed.

```sh
typst compile paper/manuscript.typ paper/manuscript.pdf
```

For the formal results, install Elan and run the following in the project root.

```sh
lake exe cache get Mathlib.Data.Setoid.Basic Mathlib.Logic.Function.Basic Mathlib.Probability.ProbabilityMassFunction.Constructions Mathlib.LinearAlgebra.Dimension.Constructions Mathlib.LinearAlgebra.Dimension.Finite Mathlib.Tactic.Linarith
lake build
python3 docs/probe_geometry.py
python3 docs/check_hull.py
python3 docs/check_region.py
```

The Lean theorem map is in Section 8. The accompanying Python programs use only the standard library. Section 3's quantitative observation and Section 7's discussion of convex hulls are mathematical deductions outside the Lean proofs. The literature assessment is in docs/final-priority.md.

The files in this directory are not covered by the repository's Apache 2.0 license. All rights are reserved.
