# Dynamics and the publication boundary

## The proposed prior-independence theorem has a classical antecedent

[Kemeny and Snell, *Finite Markov Chains*, §§6.3–6.4, especially Theorems 6.3.2 and 6.4.1](https://math.pku.edu.cn/teachers/yaoy/Fall2011/Kemeny-Snell_Chapter6.3-4.pdf#page=2) distinguish a common Markov transition law for all initial distributions from the Markov property for a given initial distribution. Their finite all-priors criterion requires identical probabilities of moving into each target block from states in a given source block. This is commonly called strong lumpability.

For deterministic evolution \(T\) and observation \(a\), those probabilities are indicators of \(a(Tx)=b\). The criterion reduces exactly to
\[
a(x)=a(y)\ \Longrightarrow\ a(Tx)=a(Ty).
\]
The repository's [autonomous_iff](../InformationInheritance/Dynamics.lean) gives the corresponding factorization on attainable readings. Applying [access_le_iff_laws](../InformationInheritance/Probability.lean) to the next and current observations equates this with determination of the next marginal law by the current marginal law for all discrete priors. The Lean statements allow arbitrary state types with discrete PMFs. They do not formalize a stochastic process or its history.

For a given current reading, compare only priors assigning that reading positive mass. Two point masses in the same fiber force different conditional predictions whenever their next readings differ. Otherwise every conditional prediction is the same point mass. Thus the proposed no-go result is a direct specialization in the finite setting. For a single prior, a one-step conditional matrix alone does not establish Markovianity. For example, under uniform independent bits, swapping the bits and reading the first produces fair one-step predictions, yet the reading two steps later repeats the first exactly.

## Closely related work

- [Baez and Courser, *Coarse-Graining Open Markov Processes*, Theorem 3.10](https://math.ucr.edu/home/baez/coarse_graining.pdf#page=13) equate independence of a stochastic section, factorization of the projected generator, and equality on projected basis states within blocks. Their setting uses finite continuous-time generators. This is a close structural analogue.
- [Bian and Abate, *On the Relationship between Bisimulation and Trace Equivalence in an Approximate Probabilistic Context*](https://arxiv.org/abs/1701.04547) bound finite-horizon trace total variation by \(1-(1-\varepsilon)^k\) under their approximate bisimulation hypothesis. That bound concerns labelled Markov chains. In the deterministic model, worst-case one-step total variation over unrestricted within-fiber priors is already zero or one, by the point-mass argument.
- [Artstein, *Distributions of random sets and random selections* (1983)](https://weizmann.elsevierpure.com/en/publications/distributions-of-random-sets-and-random-selections/) characterizes possible selection laws through inequalities. This literature is relevant if varying the unknown distribution within each fiber while fixing the observed marginal.

## One bounded extension worth verifying

For an attainable reading \(r\), define \(R_r=\{a(Tx):a(x)=r\}\). Allow arbitrary discrete priors on its fiber. The possible next-reading laws are precisely all PMFs supported on \(R_r\). The forward direction follows from support under pushforward. For the converse choose one witness state for each reachable reading and transport the desired PMF along that section. Uniqueness is the singleton case. This proof sketch is an elementary consequence of a section and has not been added to Lean. It gives a concrete formalization target without claiming a new mathematical theorem, deriving a preferred prior, or expanding to full path laws.
