import InformationInheritance.Dynamics
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Discrete laws are inputs. No prior is selected by the observation. -/
namespace InformationInheritance

universe u
variable {S : Type u} (a b : Observation.{u,u} S)

/-- The law of readings under a supplied state distribution. -/
noncomputable def Observation.law (p : PMF S) : PMF a.Output := p.map a.read

open scoped Classical in
/-- A reading receives the combined mass of its indistinguishability class. -/
theorem law_apply (p : PMF S) (y : a.Output) :
    a.law p y = ∑' x, if y = a.read x then p x else 0 := by
  exact PMF.map_apply a.read p y

/-- Deterministic processing of readings pushes their law forward by the same map. -/
theorem law_post {Y : Type u} (g : a.Output → Y) (p : PMF S) :
    (a.post g).law p = (a.law p).map g :=
  (PMF.map_comp a.read p g).symm

/-- Point masses distinguish different outcomes. -/
private theorem point_injective {X : Type u} : Function.Injective (@PMF.pure X) := by
  intro x y h
  have hs := congrArg PMF.support h
  simpa using hs

/-- Accessibility is represented exactly by distinguishability of discrete laws.
Forward transport uses a decoder. Point masses suffice for the converse. -/
theorem access_le_iff_laws :
    access a ≤ access b ↔ ∀ p q : PMF S, b.law p = b.law q → a.law p = a.law q := by
  constructor
  · intro h p q he
    obtain ⟨x, _⟩ := p.support_nonempty
    letI : Nonempty S := ⟨x⟩
    let d := a.read ∘ Function.invFun b.read
    have hd : d ∘ b.read = a.read := by
      funext s
      exact (access_le_iff a b).mp h _ _ (Function.invFun_eq ⟨s, rfl⟩)
    have hm := congrArg (PMF.map d) he
    simpa only [Observation.law, PMF.map_comp, hd] using hm
  · intro h
    apply (access_le_iff a b).mpr
    intro x y e
    apply point_injective
    have he : b.law (PMF.pure x) = b.law (PMF.pure y) := by
      simp only [Observation.law, PMF.pure_map, e]
    simpa only [Observation.law, PMF.pure_map] using h _ _ he

/-- A reading law determines the full discrete state law for every prior exactly
when access is maximal. -/
theorem law_injective_iff : Function.Injective a.law ↔ access a = ⊤ := by
  let i : Observation.{u,u} S := ⟨S, id⟩
  have hi : access i = ⊤ := (access_top_iff i).mpr Function.injective_id
  rw [← top_le_iff, ← hi, access_le_iff_laws]
  change Function.Injective a.law ↔ ∀ p q, a.law p = a.law q → p.map id = q.map id
  simp only [PMF.map_id]
  exact ⟨fun h _ _ e => h e, fun h x y => h x y⟩

/-- Strict coarsening erases a distinction between some pair of input laws,
and every such erased distinction witnesses strict loss. -/
theorem strict_loss_laws_iff {Y : Type u} (g : a.Output → Y) :
    access (a.post g) < access a ↔
      ∃ p q : PMF S, (a.post g).law p = (a.post g).law q ∧ a.law p ≠ a.law q := by
  rw [lt_iff_le_not_le, and_iff_right (access_post_le a g), access_le_iff_laws]
  simp only [not_forall, Classical.not_imp, exists_prop]

end InformationInheritance
