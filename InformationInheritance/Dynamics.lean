import InformationInheritance.Inheritance

/-! Information at arbitrary scales and trajectories with no new input. -/
namespace InformationInheritance

universe u
variable {S : Type u}

-- Transport arbitrary joins along the partition representation, retaining the existing order.
noncomputable instance : CompleteLattice (Access.{u,u} S) := by
  let e := partitionIso S
  letI : SupSet (Access.{u,u} S) := ⟨fun A => e.symm (sSup (e '' A))⟩
  apply completeLatticeOfSup
  intro A
  constructor
  · intro a ha
    change a ≤ e.symm (sSup (e '' A))
    rw [e.le_symm_apply]
    exact le_sSup ⟨a, ha, rfl⟩
  · intro b hb
    change e.symm (sSup (e '' A)) ≤ b
    rw [e.symm_apply_le]
    exact sSup_le (by rintro _ ⟨a, ha, rfl⟩; exact e.monotone (hb ha))

variable (a b : Observation.{u,u} S)

/-- Combining readings realizes the lattice join. -/
theorem joint_eq_sup : access (a.joint b) = access a ⊔ access b :=
  le_antisymm ((joint_le_iff a b _).mpr ⟨le_sup_left, le_sup_right⟩)
    (sup_le ((joint_le_iff a b _).mp le_rfl).1 ((joint_le_iff a b _).mp le_rfl).2)

/-- The meet contains exactly the properties decodable from either reading independently. -/
theorem shared_iff (p : Observation.{u,u} S) :
    access p ≤ access a ⊓ access b ↔ a.Inherits p.read ∧ b.Inherits p.read := by
  rw [le_inf_iff, access_le_iff_factors, access_le_iff_factors]

/-- Maximal accessibility means the observation separates every state pair. -/
theorem access_top_iff : access a = ⊤ ↔ Function.Injective a.read := by
  rw [← (partitionIso S).injective.eq_iff, OrderIso.map_top]
  exact (Setoid.injective_iff_ker_bot a.read).symm

/-- Minimal accessibility means every pair produces the same reading. -/
theorem access_bot_iff : access a = ⊥ ↔ ∀ x y, a.read x = a.read y := by
  rw [eq_bot_iff, ← (partitionIso S).le_iff_le, OrderIso.map_bot]
  change (⊤ : Setoid S) ≤ a.kernel ↔ _
  exact ⟨fun h x y => @h x y trivial, fun h x y _ => h x y⟩

/-- A second reading is redundant precisely when the first already determines it. -/
theorem redundant_iff : access (a.joint b) = access a ↔ a.Inherits b.read := by
  rw [joint_eq_sup, sup_eq_left, access_le_iff_factors]

/-- A processing step conserves all accessible distinctions iff it is injective
on the readings that actually occur. -/
theorem conserved_iff {Y : Type u} (g : a.Output → Y) :
    access (a.post g) = access a ↔ Set.InjOn g (Set.range a.read) :=
  (access_eq_iff _ _).trans (a.lossless_iff g)

/-- Strict loss occurs exactly when some previously distinct readings merge. -/
theorem strict_loss_iff {Y : Type u} (g : a.Output → Y) :
    access (a.post g) < access a ↔
      ∃ x y, a.read x ≠ a.read y ∧ g (a.read x) = g (a.read y) := by
  rw [lt_iff_le_not_le, and_iff_right (access_post_le a g), access_le_iff]
  simp only [Observation.post, Function.comp_apply, not_forall, Classical.not_imp]
  simp only [exists_prop, and_comm]

/-- In a sequence of recoverable steps, later stages cannot exceed earlier ones. -/
theorem trajectory_antitone (f : ℕ → Observation.{u,u} S)
    (step : ∀ n, (f n).Inherits (f (n+1)).read) :
    Antitone (fun n => access (f n)) :=
  antitone_nat_of_succ_le fun n => (access_le_iff_factors _ _).mpr (step n)

/-- Equal endpoint information forces conservation at every intermediate stage
of a trajectory without new input. -/
theorem conserved_between (f : ℕ → Observation.{u,u} S)
    (step : ∀ n, (f n).Inherits (f (n+1)).read)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (h : access (f i) = access (f k)) :
    access (f j) = access (f i) := by
  have ht := trajectory_antitone f step
  exact le_antisymm (ht hij) (h.symm ▸ (show access (f k) ≤ access (f j) from ht hjk))

/-- Observe the system after one deterministic state transition. -/
def Observation.afterStep (T : S → S) : Observation.{u,u} S :=
  ⟨a.Output, a.read ∘ T⟩

/-- A scale admits autonomous dynamics on attainable readings exactly when
states that agree at this scale still agree after one state transition. -/
theorem autonomous_iff (T : S → S) :
    access (a.afterStep T) ≤ access a ↔
      ∃ F : Set.range a.read → Set.range a.read, ∀ x,
        F (Set.rangeFactorization a.read x) = Set.rangeFactorization a.read (T x) := by
  rw [access_le_iff]
  change _ ↔ a.Inherits (Set.rangeFactorization a.read ∘ T)
  rw [Observation.inherits_iff]
  exact ⟨fun h x y e => Subtype.ext (h x y e),
    fun h x y e => congrArg Subtype.val (h x y e)⟩

end InformationInheritance
