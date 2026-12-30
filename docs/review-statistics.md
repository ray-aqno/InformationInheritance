# Statistical comparison and a restricted-prior question

This targeted search compares [Probability.lean](../InformationInheritance/Probability.lean) with experiment comparison and statistical identification. It does not establish priority.

## Where the current assertions fit

- [Blackwell (1951), Comparison of Experiments](https://www.degruyterbrill.com/document/doi/10.1525/9780520411586-009/html) uses attainable decision risks. [Bertschinger and Rauh (2014), Theorem 4](https://arxiv.org/pdf/1401.3146) states the equivalence of decision dominance and stochastic postprocessing for finite channels. [Raginsky (2011), §III.A](https://maxim.ece.illinois.edu/pubs/raginsky_ISIT11.pdf) describes this as simulation from one use of the channel.
- **Our deduction.** In the finite deterministic case, converting B into A by a stochastic postprocessor forces every attainable reading B(x) to produce the point mass at A(x). Hence A must be constant on each B-fiber. Conversely a decoder on attainable outputs gives this postprocessor. This recovers the repository's factorization criterion for nonempty finite alphabets. The Lean development does not formalize risk comparison.
- [Rothenberg (1971), §2, definitions 1–2](https://pages.stern.nyu.edu/~dbackus/Identification/id/Rothenberg_id_Econometrica_71.pdf) distinguishes parameter points by their observable distributions. In the finite case take the unknown parameter to be the input distribution p and the observation model to be B₍*₎p. The right side of `access_le_iff_laws` asks whether the functional A₍*₎p is identified by that model. `law_injective_iff` takes the functional to be p itself. This is a comparison of exact population laws. It gives no finite-sample estimation procedure.
- **Novelty judgment.** No exact source for the Lean wording was found here. The proof by a decoder and point masses makes the claim an elementary consequence of standard ideas. The Lean result covers PMFs on arbitrary state types. It does not select a probability distribution or require finite support.

## Guardrail for the paper

Consider a binary channel B which flips the input with probability 1/4. An input probability t produces an output probability 1/4 + t/2, an injective function of t. Thus the law test orders the identity below B. Yet each output occurs under both inputs, so no stochastic decoder recovers both inputs perfectly from individual observations. This elementary example shows exactly where comparison of laws diverges from Blackwell simulation. Further, [Bertschinger and Rauh (2014)](https://arxiv.org/abs/1401.3146) prove the general Blackwell order need not be a lattice. Keep deterministic readings explicit in any lattice claim.

## A narrow extension worth checking

The following is our derivation, now [verified in Lean](../InformationInheritance/Priors.lean) with publication novelty unresolved. Fix a finite state set of size n ≥ 2 and a family F of input distributions. Require the equivalence in `access_le_iff_laws` to hold for every deterministic A and B after restricting both input laws to F.

**Criterion.** This holds exactly when each pair of distinct states x,y has two distinct members of F agreeing outside {x,y}.

- Necessity follows by taking A to be the identity and B to merge just x,y. Refinement fails. A witness must be distinct and must agree on every singleton outside the merged pair.
- For sufficiency, any failed refinement has x,y with B(x)=B(y) and A(x)≠A(y). The promised two laws transfer a nonzero amount of mass between x and y. B hides the transfer and A detects it. The forward implication holds for any F by factorization.
- Each unordered pair of distinct priors witnesses at most one state pair. Thus at least n priors are required. Exactly n strictly positive priors suffice by mixing each point mass with the same positive baseline at a fixed mixing weight strictly between zero and one.

This minimum concerns tests using *only the pattern of equality between pushed-forward laws*. If one can use exact numerical probabilities, a single distribution with unique subset sums can already encode a finite partition. A test family that distinguishes all partitions by numerical values answers a different question. Check adjacent work on identifying partitions by test distributions and linear identifiability before claiming originality.
