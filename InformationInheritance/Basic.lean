import Mathlib.Data.Setoid.Basic
import Mathlib.Logic.Function.Basic

/-! Deterministic accessibility on a system whose possible states form a type S. -/

namespace InformationInheritance

universe u v w

/-- An observation bundles its possible readings with the map from system states. -/
structure Observation (S : Type u) where
  Output : Type v
  read : S → Output

namespace Observation

variable {S : Type u} (a : Observation.{u,v} S)

/-- Two states are indistinguishable when their readings coincide. -/
def kernel : Setoid S := Setoid.ker a.read

/-- Indistinguishability is reflexive, symmetric and transitive. -/
theorem indistinguishability_equivalence : Equivalence a.kernel.r :=
  a.kernel.iseqv

/-- Postprocess a reading without accessing the underlying state again. -/
def post {Y : Type w} (g : a.Output → Y) : Observation S :=
  ⟨Y, g ∘ a.read⟩

/-- Postprocessing preserves every existing indistinguishability pair. -/
theorem kernel_le_post {Y : Type w} (g : a.Output → Y) :
    a.kernel ≤ (a.post g).kernel :=
  fun _ _ h => congrArg g h

/-- No distinctions are lost exactly when postprocessing separates attainable readings. -/
theorem lossless_iff {Y : Type w} (g : a.Output → Y) :
    (a.post g).kernel = a.kernel ↔ Set.InjOn g (Set.range a.read) := by
  constructor
  · intro h _ hx _ hy he
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    have hp : (a.post g).kernel x y := he
    rw [h] at hp
    exact hp
  · intro h
    exact le_antisymm (fun x y he => h ⟨x, rfl⟩ ⟨y, rfl⟩ he) (a.kernel_le_post g)

/-- Every attainable reading identifies a unique state exactly when the kernel is equality. -/
theorem unique_state_iff :
    (∀ y ∈ Set.range a.read, ∃! x, a.read x = y) ↔ a.kernel = ⊥ := by
  rw [kernel, ← Setoid.injective_iff_ker_bot]
  constructor
  · intro h x y he
    exact (h _ ⟨y, rfl⟩).unique he rfl
  · rintro h _ ⟨x, rfl⟩
    exact ⟨x, rfl, fun _ he => h he⟩

/-- For nonempty systems, a total exact decoder exists exactly for injective observations. -/
theorem decoder_iff [Nonempty S] :
    (∃ d : a.Output → S, Function.LeftInverse d a.read) ↔ Function.Injective a.read :=
  Function.injective_iff_hasLeftInverse.symm

end Observation

/-- Identify observations that distinguish exactly the same state pairs. -/
abbrev Access (S : Type u) := Quotient (Setoid.ker (Observation.kernel.{u,v} (S := S)))

variable {S : Type u}

/-- Forget the labels of readings, retaining the accessible distinctions. -/
def access (a : Observation.{u,v} S) : Access.{u,v} S := Quotient.mk _ a

/-- Equality of accessibility classes is precisely equality of kernels. -/
theorem access_eq_iff (a b : Observation.{u,v} S) :
    access a = access b ↔ a.kernel = b.kernel := by
    constructor
    · exact Quotient.exact
    · intro h
      apply Quotient.sound
      exact h

/-- More accessible information corresponds to a smaller kernel. -/
def Access.partition : Access.{u,v} S → OrderDual (Setoid S) :=
  Quotient.lift (fun a => OrderDual.toDual a.kernel) (fun _ _ h => congrArg OrderDual.toDual h)

/-- The partition determines the accessibility class uniquely. -/
theorem Access.partition_injective :
    Function.Injective (Access.partition.{u,v} (S := S)) := by
  intro x y
  induction x, y using Quotient.inductionOn₂ with
  | _ a b => exact (access_eq_iff a b).mpr

instance : PartialOrder (Access.{u,v} S) :=
  PartialOrder.lift Access.partition Access.partition_injective

/-- Observation b provides at least as much information as a iff every pair
confused by b is also confused by a. -/
theorem access_le_iff (a b : Observation.{u,v} S) :
    access a ≤ access b ↔ ∀ x y, b.read x = b.read y → a.read x = a.read y := by
  change b.kernel ≤ a.kernel ↔ _
  exact ⟨fun h _ _ he => h he, fun h x y => h x y⟩

/-- Postprocessing cannot increase accessible information. -/
theorem access_post_le (a : Observation.{u,v} S) {Y : Type v} (g : a.Output → Y) :
    access (a.post g) ≤ access a :=
  a.kernel_le_post g

end InformationInheritance
