# Prior work on deterministic information orders

**Assessment.** The deterministic core is a mechanization of the established lattice of information. The strongest direct overlap is a single proposition covering refinement, postprocessing and factorization. Cite this early.

| Repository result | Closest prior result and qualification |
|---|---|
| `partitionIso`, complete lattice, `joint_eq_sup`, `shared_iff` | [Hunt, Sands & Stucki, §2](https://research.chalmers.se/publication/534365/file/534365_Fulltext.pdf#page=6) give the classical equivalence relation lattice, its reverse inclusion convention and a kernel join example. [Li & Chong, *On a Connection between Information and Group Lattices*](https://www.mdpi.com/1099-4300/13/3/683) identify random-variable information elements with partitions and describe the functional order. The Lean results use all states, including those a particular prior would ignore. |
| `access_le_iff_factors`, `inherits_iff`, `inherits_of_access_le` | [Hunt, Sands & Stucki, §2.1, Proposition 1](https://research.chalmers.se/publication/534365/file/534365_Fulltext.pdf#page=7) equate kernel refinement with factorization and inclusion of obtainable postprocessings. Proposition 2 gives the corresponding containment of possible-state sets. Our range-restricted decoder handles empty systems and impossible readings cleanly. |
| `strict_loss_iff`, `conserved_iff`, `trajectory_antitone` | Direct consequences of kernel inclusion, equality and transitivity. The same order already serves as a semantic model of deterministic information flow in [*A Quantale of Information*](https://research.chalmers.se/publication/528939/file/528939_Fulltext.pdf). The richer quantale operations there are outside this project. |
| `access_le_iff_laws` | [Malacaria](https://arxiv.org/abs/1101.3453) already compares deterministic partitions via quantitative tests across priors. The repository tests equality of two pushed-forward laws, a different test. Its proof follows readily from factorization and separation by point masses. Treat as a useful bridge with modest independent novelty. |

## A small test of the representation

An order embedding need not preserve joins. Compare observing the **joint law** with observing the **pair of marginal laws**. On two bits the equal mixture of 00 and 11 and the equal mixture of 01 and 10 give identical marginals and disjoint joint supports. This separates the two operations even for finite deterministic readings.

A more ambitious optional proof would characterize when they agree for all PMFs. Connect left and right reading values by an edge for each attainable pair. A cycle permits two alternating uniform edge assignments with identical marginals. In a forest, the midpoint of any two joint laws with the same marginals has acyclic support and hence is extreme, forcing the laws to coincide. The midpoint lives on countably many edges even for arbitrary output types. This is a deduction from [Mukerjee (1985), Theorem 2.1, credited to Letac](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-29/issue-2/Supports-of-extremal-measures-with-given-marginals/10.1215/ijm/1256045728.pdf). Neither the example nor this criterion is currently proved in the repository. Keep the criterion outside the main paper if dynamics is the focus.

## Limits of the search

Targeted searches covered information lattices, kernel factorization, quantitative information flow and public mechanizations under Lean, Coq, Isabelle and Agda. [Affeldt and colleagues](https://staff.aist.go.jp/reynald.affeldt/documents/ieice2013.pdf) mechanize Shannon coding theorems in Coq, a different result. No exact end-to-end Lean match surfaced in this search. Indexing and naming vary, so avoid priority claims. A reusable formal development linking the exact deterministic order to discrete distributional tests can be presented as an artifact with explicit scope.
