import InformationInheritance.Symmetry

/-! Numerical tests for accessibility. Only deterministic data processing is needed. -/
namespace InformationInheritance
open scoped ENNReal Classical
universe u v

/-- A separating score that cannot increase under deterministic processing.
No symmetry or triangle inequality is assumed. -/
structure Divergence where
  score : {X : Type u} → PMF X → PMF X → ℝ≥0∞
  zero_iff : ∀ {X : Type u} (p q : PMF X), score p q = 0 ↔ p = q
  map_le : ∀ {X Y : Type u} (g : X → Y) (p q : PMF X),
    score (p.map g) (q.map g) ≤ score p q

variable {S : Type u} {I : Type v} (D : Divergence.{u})

/-- A reversible change of labels preserves the numerical score. -/
theorem Divergence.relabel (e : Equiv.Perm S) (p q : PMF S) :
    D.score (p.map e) (q.map e) = D.score p q := by
  apply le_antisymm (D.map_le _ _ _)
  simpa [PMF.map_comp, Equiv.symm_comp_self, PMF.map_id] using D.map_le e.symm (p.map e) (q.map e)

/-- Numerical comparisons on a fixed family determine every accessibility comparison. -/
def Tests (f : I → PMF S) : Prop :=
  ∀ a b : Observation.{u,u} S, access a ≤ access b ↔
    ∀ i j, D.score (a.law (f i)) (a.law (f j)) ≤ D.score (b.law (f i)) (b.law (f j))

/-- Any family sufficient for equality tests is sufficient for numerical tests.
Factorization gives the forward inequality and zero separation reflects equality. -/
theorem Universal.tests {f : I → PMF S} (hf : Universal f) : Tests D f := by
  intro a b
  constructor
  · intro h i j
    obtain ⟨x,_⟩ := (f i).support_nonempty
    letI : Nonempty S := ⟨x⟩
    let d := a.read ∘ Function.invFun b.read
    have hd : d ∘ b.read = a.read := by
      funext s
      exact (access_le_iff a b).mp h _ _ (Function.invFun_eq ⟨s, rfl⟩)
    simpa only [Observation.law, PMF.map_comp, hd] using D.map_le d (b.law (f i)) (b.law (f j))
  · intro h
    apply (hf a b).mpr
    intro i j he
    have hh := h i j
    rw [(D.zero_iff _ _).mpr he] at hh
    exact (D.zero_iff _ _).mp (nonpos_iff_eq_zero.mp hh)

/-- All discrete priors represent accessibility through score inequalities. -/
theorem access_le_iff_score (a b : Observation.{u,u} S) :
    access a ≤ access b ↔ ∀ p q, D.score (a.law p) (a.law q) ≤ D.score (b.law p) (b.law q) :=
  Universal.tests D (f := @id (PMF S)) access_le_iff_laws a b

/-- On a nontrivial finite system numerical tests need at least one nonuniform prior. -/
theorem Tests.nonuniform [Fintype S] [Nontrivial S] {f : I → PMF S} (ht : Tests D f) :
    ∃ i x y, f i x ≠ f i y := by
  by_contra! hu
  let a : Observation.{u,u} S := ⟨S,id⟩
  obtain ⟨x,y,ne⟩ := exists_pair_ne S
  let b : Observation.{u,u} S := ⟨S, fun _ => x⟩
  apply ne
  apply (access_le_iff a b).mp _ x y rfl
  apply (ht a b).mpr
  intro i j
  rw [constant_unique _ _ (hu i) (hu j), (D.zero_iff _ _).mpr rfl]
  exact bot_le

/-- For permutation-closed families numerical tests are complete exactly when
the family contains a nonuniform prior. -/
theorem symmetric_tests_iff [Fintype S] [Nontrivial S] {f : I → PMF S}
    (hs : SymmetricFamily f) : Tests D f ↔ ∃ i x y, f i x ≠ f i y :=
  ⟨Tests.nonuniform D, fun h => Universal.tests D (universal_iff.mpr (hs.covers h))⟩

/-- The state-count lower bound survives numerical comparison under family symmetry. -/
theorem Tests.card_le [Fintype S] [Nontrivial S] [Fintype I] {f : I → PMF S}
    (ht : Tests D f) (hs : SymmetricFamily f) : Fintype.card S ≤ Fintype.card I :=
  (universal_iff.mpr (hs.covers (ht.nonuniform D))).card_le

/-- The lower bound is attained by a symmetric full-support family. -/
theorem minimum_symmetric_tests (S : Type u) [Fintype S] [Nontrivial S] :
    IsLeast {m : ℕ | ∃ f : Fin m → PMF S, SymmetricFamily f ∧ Tests D f ∧ ∀ i z, 0 < f i z}
      (Fintype.card S) := by
  constructor
  · let e := Fintype.equivFin S
    let f := fun i => boosted (e.symm i)
    have hs : SymmetricFamily f := by
      intro i σ
      obtain ⟨j,h⟩ := boosted_symmetric (e.symm i) σ
      exact ⟨e j, by simpa [f] using h⟩
    refine ⟨f,hs,Universal.tests D (universal_iff.mpr ?_),fun _ _ => boosted_pos _ _⟩
    intro x y ne
    obtain ⟨i,j,h⟩ := boosted_universal.coversPairs x y ne
    exact ⟨e i,e j, by simpa [f] using h⟩
  · rintro m ⟨f,hs,ht,_⟩
    simpa using ht.card_le D hs

end InformationInheritance
