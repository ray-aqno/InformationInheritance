import InformationInheritance.Rank

/-! Extremal comparisons for testing an entire deterministic observation order. -/
namespace InformationInheritance
open scoped Classical ENNReal
universe u v
variable {S : Type u} {I : Type v}

/-- Read one of two labels according to membership in a cut. -/
noncomputable def cut (C : Set S) (x y : S) : Observation.{u,u} S :=
  ⟨S, fun z => if z ∈ C then x else y⟩

/-- Identify only the selected pair, preserving every other label. -/
noncomputable def merge (x y : S) : Observation.{u,u} S :=
  ⟨S, fun z => if z = x then y else z⟩

/-- A cut separating a merged pair always witnesses failed refinement. -/
theorem cut_failure {C : Set S} {x y : S} (hx : x ∈ C) (hy : y ∉ C) :
    ¬ access (cut C x y) ≤ access (merge x y) := by
  have ne : x ≠ y := fun e => hy (e ▸ hx)
  intro h
  have e := (access_le_iff _ _).mp h x y (by simp [merge, ne.symm])
  simp [cut,hx,hy,ne] at e

/-- Any failure persists after reducing the first reading to one event
and refining the second until it merges only a single pair. -/
theorem extremal_failure (a b : Observation.{u,u} S) (bad : ¬ access a ≤ access b) :
    ∃ (C : Set S) (x y : S), x ∈ C ∧ y ∉ C ∧
      access (cut C x y) ≤ access a ∧ access b ≤ access (merge x y) := by
  rw [access_le_iff] at bad
  push_neg at bad
  obtain ⟨x,y,hb,ha⟩ := bad
  refine ⟨{z | a.read z = a.read x},x,y,rfl,ha.symm,?_,?_⟩
  · apply (access_le_iff _ _).mpr
    intro z w e
    simp [cut,e]
  · apply (access_le_iff _ _).mpr
    have keep (z) : b.read ((merge x y).read z) = b.read z := by
      change b.read (if z = x then y else z) = _
      split
      · subst z
        exact hb.symm
      · rfl
    intro z w e
    exact (keep z).symm.trans ((congrArg b.read e).trans (keep w))

/-- For any separating score with data processing, the fixed family is
complete iff some pair of probes wins strictly on each cut versus merge. -/
theorem tests_iff_cuts (D : Divergence.{u}) (f : I → PMF S) :
    Tests D f ↔ ∀ (C : Set S) (x y : S), x ∈ C → y ∉ C → ∃ i j,
      D.score ((merge x y).law (f i)) ((merge x y).law (f j)) <
      D.score ((cut C x y).law (f i)) ((cut C x y).law (f j)) := by
  constructor
  · intro ht C x y hx hy
    have h := cut_failure hx hy
    rw [ht] at h
    push_neg at h
    exact h
  · intro check a b
    refine ⟨fun h i j => (access_le_iff_score D a b).mp h _ _, ?_⟩
    intro le
    by_contra bad
    obtain ⟨C,x,y,hx,hy,l,r⟩ := extremal_failure a b bad
    obtain ⟨i,j,h⟩ := check C x y hx hy
    exact (not_le_of_gt h) (((access_le_iff_score D _ _).mp l _ _).trans
      ((le i j).trans ((access_le_iff_score D _ _).mp r _ _)))

/-- The same reduced comparisons preserve the exact requested TV margin. -/
theorem margin_iff_cuts (f : I → PMF S) (γ : ℝ≥0∞) :
    Margin f γ ↔ ∀ (C : Set S) (x y : S), x ∈ C → y ∉ C → ∃ i j,
      γ + tv ((merge x y).law (f i)) ((merge x y).law (f j)) ≤
        tv ((cut C x y).law (f i)) ((cut C x y).law (f j)) := by
  constructor
  · exact fun hm _ _ _ hx hy => hm _ _ (cut_failure hx hy)
  · intro check a b bad
    obtain ⟨C,x,y,hx,hy,l,r⟩ := extremal_failure a b bad
    obtain ⟨i,j,h⟩ := check C x y hx hy
    exact ⟨i,j,(add_le_add_left ((access_le_iff_score variation _ _).mp r _ _) γ).trans
      (h.trans ((access_le_iff_score variation _ _).mp l _ _))⟩

end InformationInheritance
