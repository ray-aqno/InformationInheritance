# Referee synthesis and revision record

Three AI reviewers independently assessed the original eight-page Typst draft in manuscript.pdf. Their reports precede the six-page LaTeX revision. This is internal review. External peer review and historical priority remain open.

**Editorial decision — revise before submission.** The strongest contribution is the exact attainable radius–margin region, especially the explicit realization of every point. The rank obstruction explains why having many pairwise comparisons cannot compensate for too few input laws. The evidence supports keeping both results in a single focused paper.

| Report | Assessment | Response in revised.tex |
|---|---|---|
| [Mathematics](referee-math.md) | Minor revision. No blocking proof error identified. | Clarified saturation and repeated rows, proved the exact 5/8 example on paper, and mapped finite extrema to the Lean predicates. |
| [Novelty](referee-novelty.md) | Major revision to framing. No exact antecedent identified in the targeted search. | Explained the fixed menu and correlated comparisons, situated the cut reduction and canonical construction in prior work, and highlighted the equal-hull example. |
| [Editorial](referee-editorial.md) | Revise before submission. The resource count needed a decision problem. | Derived the gain M/2 for binary guessing, distinguished input laws from samples and added labeled diagrams of the two regions. |

## Reproduction

From the repository root, run the following. Tectonic 0.15.0 compiled the revised edition. The first run may fetch TeX packages. See paper/README.md for Lean cache setup and the original Typst build. Its section references concern the original draft. Section 7 of the revision gives the new theorem map.

```sh
(cd paper && tectonic revised.tex)
lake build
python3 docs/probe_geometry.py
python3 docs/check_hull.py
python3 docs/check_region.py
```

The Lean build and numerical checks passed, including 272 exact region cases. The numerical examples and prose deductions have the verification scope stated in Section 7. The archive includes a source snapshot. Before submission, supply author details and a stable public artifact link, and obtain independent human review of the revised version.
