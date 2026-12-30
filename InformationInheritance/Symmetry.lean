import InformationInheritance.Priors

/-! Permutation symmetry for single priors and families of probes. -/
namespace InformationInheritance
open scoped ENNReal Classical
universe u v
variable {S : Type u} {I : Type v}

/-- A family is closed under every permutation of the underlying state labels. -/
def SymmetricFamily (f : I → PMF S) : Prop :=
  ∀ i (e : Equiv.Perm S), ∃ j, ∀ z, f j (e z) = f i z

/-- Invariance of one law forces all individual masses to agree, and conversely. -/
theorem invariant_iff (p : PMF S) :
    (∀ (e : Equiv.Perm S) z, p (e z) = p z) ↔ ∀ x y, p x = p y := by
  constructor
  · intro h x y
    simpa using h (Equiv.swap y x) y
  · exact fun h _ _ => h _ _

/-- Renaming states and transporting the prior leaves the reading law unchanged. -/
theorem relabel_law (a : Observation.{u,u} S) (e : Equiv.Perm S) (p : PMF S) :
    (Observation.mk a.Output (a.read ∘ e.symm)).law (p.map e) = a.law p := by
  simp [Observation.law, PMF.map_comp, Function.comp_def]

/-- The boosted family changes its selected index along with the state labels. -/
theorem boosted_symmetric [Fintype S] : SymmetricFamily (boosted (S := S)) := by
  intro i e
  exact ⟨e i, fun z => by simp [boosted]⟩

/-- A single unequal pair of masses in a permutation-closed family supplies
a transfer for every pair of distinct states. -/
theorem SymmetricFamily.covers {f : I → PMF S} (hs : SymmetricFamily f)
    (hne : ∃ i x y, f i x ≠ f i y) : CoversPairs f := by
  obtain ⟨i,u,v,h⟩ := hne
  intro x y hxy
  obtain ⟨j,hj⟩ := hs i (Equiv.swap u x)
  let t := Equiv.swap u x v
  have tx : t ≠ x := by
    intro eq
    have hv : v = u := (Equiv.swap u x).injective (by simpa [t] using eq)
    exact h (by rw [hv])
  obtain ⟨k,hk⟩ := hs j (Equiv.swap t y)
  have diff : f k x ≠ f k y := by
    have l := hk x
    rw [Equiv.swap_apply_of_ne_of_ne tx.symm hxy] at l
    have r := hk t
    rw [Equiv.swap_apply_left] at r
    have hx := hj u
    rw [Equiv.swap_apply_left] at hx
    rw [l,r,hx,show f j t = f i v from hj v]
    exact h
  obtain ⟨m,hm⟩ := hs k (Equiv.swap x y)
  refine ⟨m,k,?_,fun z zx zy => by simpa [Equiv.swap_apply_of_ne_of_ne zx zy] using hm z⟩
  intro eq
  exact diff (by simpa [eq] using hm y)

/-- Two constant-mass laws on the same finite system coincide by normalization. -/
theorem constant_unique [Fintype S] (p q : PMF S)
    (hp : ∀ x y, p x = p y) (hq : ∀ x y, q x = q y) : p = q := by
  apply PMF.ext
  intro x
  letI : Nonempty S := ⟨x⟩
  have norm (r : PMF S) (hr : ∀ i j, r i = r j) :
      (Fintype.card S : ℝ≥0∞) * r x = 1 := by
    simpa [tsum_fintype, fun z => hr z x, nsmul_eq_mul] using r.tsum_coe
  exact (ENNReal.mul_right_inj (by exact_mod_cast Fintype.card_ne_zero) (by simp)).mp
    ((norm p hp).trans (norm q hq).symm)

/-- A surjection merging two of three states cannot carry an invariant law
to an invariant law. Thus uniformity cannot commute with every coarse-graining. -/
theorem uniform_obstruction (p : PMF (Option Bool)) (h : ∀ x y, p x = p y) :
    ∃ g : Option Bool → Bool, Function.Surjective g ∧ (p.map g) true ≠ (p.map g) false := by
  let g : Option Bool → Bool := fun z => z.getD false
  refine ⟨g, fun b => ⟨some b, rfl⟩, ?_⟩
  have nz : p none ≠ 0 := by
    intro e
    have zero (x) := (h x none).trans e
    simpa [zero] using p.tsum_coe
  simp [PMF.map_apply, tsum_fintype, Fintype.sum_option, g]
  exact fun e => nz ((ENNReal.add_left_inj (p.apply_ne_top (some false))).mp
    (by rw [zero_add, ← e, h (some true) (some false)]))

/-- An invariant input law cannot tell a reading map from any permutation
of its input labels, even if the full numerical output law is visible. -/
theorem invariant_law [Fintype S] (p : PMF S) (hp : ∀ x y, p x = p y)
    (a : Observation.{u,u} S) (e : Equiv.Perm S) :
    (Observation.mk a.Output (a.read ∘ e.symm)).law p = a.law p := by
  have he : p.map e = p := by
    apply PMF.ext
    intro z
    have test (t : S) : z = e t ↔ t = e.symm z := by
      rw [Equiv.eq_symm_apply, eq_comm]
    simp [PMF.map_apply, tsum_fintype, test, hp (e.symm z) z]
  simpa only [he] using relabel_law a e p

end InformationInheritance
