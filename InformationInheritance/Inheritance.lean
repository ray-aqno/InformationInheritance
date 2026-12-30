import InformationInheritance.Basic

/-! Exact recovery, combined observations and the preservation of state properties. -/

namespace InformationInheritance

universe u v w z
variable {S : Type u}

namespace Observation

/-- A state property survives observation if its value can be decoded on attainable readings. -/
def Inherits (a : Observation.{u,v} S) {P : Type w} (p : S → P) : Prop :=
  ∃ d : Set.range a.read → P, ∀ x, d (Set.rangeFactorization a.read x) = p x

/-- A property is recoverable precisely when it is constant on each observation class. -/
theorem inherits_iff (a : Observation.{u,v} S) {P : Type w} (p : S → P) :
    a.Inherits p ↔ ∀ x y, a.read x = a.read y → p x = p y := by
  constructor
  · rintro ⟨d, hd⟩ x y h
    rw [← hd x, ← hd y]
    exact congrArg d (Subtype.ext h)
  · intro h
    refine ⟨fun y => p y.property.choose, fun x => h _ x ?_⟩
    exact (Set.rangeFactorization a.read x).property.choose_spec

/-- A property recoverable after two successive transformations was recoverable
after the first. Once a distinction disappears, later processing cannot restore it. -/
theorem Inherits.before_post {a : Observation.{u,v} S} {P : Type w} {p : S → P}
    {Y : Type z} {g : a.Output → Y} (h : (a.post g).Inherits p) : a.Inherits p :=
  (a.inherits_iff p).mpr fun x y e => ((a.post g).inherits_iff p).mp h x y (congrArg g e)

/-- Given a decoder for a property, further processing preserves that property
exactly when it merges only attainable readings with equal decoded values. -/
theorem inherits_post_iff (a : Observation.{u,v} S) {P : Type w} {p : S → P}
    (d : Set.range a.read → P) (hd : ∀ x, d (Set.rangeFactorization a.read x) = p x)
    {Y : Type z} (g : a.Output → Y) :
    (a.post g).Inherits p ↔ ∀ r s : Set.range a.read, g r.val = g s.val → d r = d s := by
  rw [inherits_iff]
  constructor
  · rintro h ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ e
    exact (hd x).trans ((h x y e).trans (hd y).symm)
  · intro h x y e
    rw [← hd x, ← hd y]
    exact h _ _ e

/-- Observe both readings of the same state. -/
def joint (a : Observation.{u,v} S) (b : Observation.{u,w} S) : Observation S :=
  ⟨a.Output × b.Output, fun x => (a.read x, b.read x)⟩

/-- A pair of states remains indistinguishable exactly when both observers confuse it. -/
theorem kernel_joint (a : Observation.{u,v} S) (b : Observation.{u,w} S) :
    (a.joint b).kernel = a.kernel ⊓ b.kernel :=
  Setoid.ext fun _ _ => Prod.mk.injEq _ _ _ _ |>.to_iff

end Observation

variable (a b : Observation.{u,v} S)

/-- The accessibility order is exactly factorization through attainable readings. -/
theorem access_le_iff_factors : access a ≤ access b ↔ b.Inherits a.read :=
  (access_le_iff a b).trans (b.inherits_iff a.read).symm

/-- Every property inherited by a less informative observation survives a more informative one. -/
theorem inherits_of_access_le {P : Type w} {p : S → P}
    (hab : access a ≤ access b) (h : a.Inherits p) : b.Inherits p :=
  (b.inherits_iff p).mpr fun x y e =>
    (a.inherits_iff p).mp h x y ((access_le_iff a b).mp hab x y e)

/-- The joint reading is the least accessibility class above both individual readings. -/
theorem joint_le_iff (c : Access.{u,v} S) :
    access (a.joint b) ≤ c ↔ access a ≤ c ∧ access b ≤ c := by
  change OrderDual.ofDual c.partition ≤ (a.joint b).kernel ↔ _
  rw [Observation.kernel_joint]
  exact le_inf_iff

/-- When readings may live in the state universe, every partition is realized by
its quotient map. Thus accessibility classes represent exactly the partitions,
ordered by reverse inclusion of indistinguishability relations. -/
def partitionIso (S : Type u) : Access.{u,u} S ≃o OrderDual (Setoid S) where
  toFun := Access.partition
  invFun r := access ⟨Quotient (OrderDual.ofDual r), Quotient.mk _⟩
  right_inv r := congrArg OrderDual.toDual (Setoid.ker_mk_eq (OrderDual.ofDual r))
  left_inv c := Access.partition_injective
    (congrArg OrderDual.toDual (Setoid.ker_mk_eq (OrderDual.ofDual c.partition)))
  map_rel_iff' := Iff.rfl

end InformationInheritance
