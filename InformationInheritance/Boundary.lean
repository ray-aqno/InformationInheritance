import InformationInheritance.Geometry

/-! Exact linear inequalities in the differences of the rows of a probe matrix. -/
namespace InformationInheritance
open scoped ENNReal Classical
open Finset
universe u v
variable {S : Type u} {I : Type v} [Fintype S]

/-- Signed difference of the probabilities assigned to an event. -/
noncomputable def contrast (p q : PMF S) (C : Set S) : ℝ :=
  ∑ z, if z ∈ C then (p z).toReal - (q z).toReal else 0

/-- Complementing an event reverses its signed difference. -/
theorem contrast_compl (p q : PMF S) (C : Set S) :
    contrast p q Cᶜ = -contrast p q C := by
  have total (r : PMF S) : ∑ z, (r z).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun z _ => r.apply_ne_top z), ← tsum_fintype,
      r.tsum_coe,ENNReal.toReal_one]
  apply eq_neg_of_add_eq_zero_left
  unfold contrast
  rw [← sum_add_distrib]
  calc
    _ = ∑ z, ((p z).toReal - (q z).toReal) := by
      apply sum_congr rfl
      intro z _
      by_cases hz : z ∈ C <;> simp [hz]
    _ = 0 := by rw [sum_sub_distrib,total,total,sub_self]

/-- Event contrasts can be evaluated before or after a deterministic map. -/
theorem contrast_map (p q : PMF S) (g : S → S) (E : Set S) :
    ENNReal.ofReal (contrast p q (g ⁻¹' E)) =
      (p.map g).toOuterMeasure E - (q.map g).toOuterMeasure E := by
  have mass (m : PMF S) : (m.map g).toOuterMeasure E =
      ENNReal.ofReal (∑ z, if g z ∈ E then (m z).toReal else 0) := by
    rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_apply,tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg (by intro z _; split <;> positivity)]
    apply sum_congr rfl
    intro z _
    by_cases hz : g z ∈ E <;> simp [Set.indicator,hz,m.apply_ne_top]
  rw [mass,mass,← ENNReal.ofReal_sub _ (sum_nonneg (by intro z _; split <;> positivity)),
    ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro z _
  by_cases hz : g z ∈ E <;> simp [hz]

/-- TV equals the contrast on a maximizing event pulled back to the input. -/
theorem tv_event (p q : PMF S) (g : S → S) :
    ∃ E : Set S, (∀ F, contrast p q (g ⁻¹' F) ≤ contrast p q (g ⁻¹' E)) ∧
      tv (p.map g) (q.map g) = ENNReal.ofReal (contrast p q (g ⁻¹' E)) := by
  obtain ⟨E,h⟩ := Finite.exists_max (fun F : Set S => contrast p q (g ⁻¹' F))
  refine ⟨E,h,le_antisymm (iSup_le fun F => sup_le ?_ ?_) ?_⟩
  · rw [← contrast_map]
    exact ENNReal.ofReal_le_ofReal (h F)
  · rw [← contrast_map]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ (h Fᶜ)
    rw [Set.preimage_compl,contrast_compl]
    unfold contrast
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro z _
    split <;> simp
  · rw [contrast_map]
    exact le_iSup_of_le E le_sup_left

/-- A binary cut sees precisely the absolute contrast of its defining event. -/
theorem tv_cut (p q : PMF S) (C : Set S) {x y : S} (ne : x ≠ y) :
    tv ((cut C x y).law p) ((cut C x y).law q) = ENNReal.ofReal |contrast p q C| := by
  let g := (cut C x y).read
  obtain ⟨E,h,e⟩ := tv_event p q g
  have pre (F : Set S) : g ⁻¹' F = if x ∈ F then (if y ∈ F then Set.univ else C)
      else (if y ∈ F then Cᶜ else ∅) := by
    ext z
    by_cases a : x ∈ F <;> by_cases b : y ∈ F <;> by_cases c : z ∈ C <;> simp [a,b,c,g,cut]
  have u : contrast p q Set.univ = 0 := by
    simpa [show contrast p q ∅ = 0 by simp [contrast]] using contrast_compl p q ∅
  refine e.trans (congrArg ENNReal.ofReal (le_antisymm ?_ ?_))
  · rw [pre]
    split <;> split
    · rw [u]; exact abs_nonneg _
    · exact le_abs_self _
    · rw [contrast_compl]; exact neg_le_abs _
    · simp [contrast]
  · rw [abs_eq_max_neg]
    apply max_le
    · simpa only [pre,Set.mem_singleton_iff,if_pos rfl,if_neg ne.symm] using h {x}
    · simpa only [pre,Set.mem_singleton_iff,if_true,if_pos rfl,if_neg ne,contrast_compl] using h {y}

/-- Every event that keeps the merged states together bounds TV from below. -/
theorem merge_lower (p q : PMF S) (x y : S) (F : Set S) (h : x ∈ F ↔ y ∈ F) :
    ENNReal.ofReal (contrast p q F) ≤ tv ((merge x y).law p) ((merge x y).law q) := by
  have pre : (merge x y).read ⁻¹' F = F := by
    ext z
    by_cases e : z = x <;> simp [merge,e,h]
  have e := contrast_map p q (merge x y).read F
  rw [pre] at e
  exact le_iSup_of_le F (le_sup_of_le_left e.le)

/-- Exact criterion on row differences. For each separating cut a row pair must
beat every event that keeps the two states together, with strict inequality. -/
theorem tests_iff_contrasts (f : I → PMF S) :
    Tests variation f ↔ ∀ (C : Set S) (x y : S), x ∈ C → y ∉ C → ∃ i j,
      ∀ F : Set S, (x ∈ F ↔ y ∈ F) → contrast (f i) (f j) F < |contrast (f i) (f j) C| := by
  rw [tests_iff_cuts]
  constructor
  · intro ht C x y hx hy
    obtain ⟨i,j,h⟩ := ht C x y hx hy
    change tv _ _ < tv _ _ at h
    rw [tv_cut _ _ _ (show x ≠ y from fun e => hy (e ▸ hx))] at h
    refine ⟨i,j,fun F hf => ?_⟩
    exact lt_of_not_ge fun le => (not_le_of_gt h)
      ((ENNReal.ofReal_le_ofReal le).trans (merge_lower _ _ x y F hf))
  · intro ht C x y hx hy
    obtain ⟨i,j,h⟩ := ht C x y hx hy
    refine ⟨i,j,?_⟩
    change tv _ _ < tv _ _
    obtain ⟨E,_,eq⟩ := tv_event (f i) (f j) (merge x y).read
    rw [tv_cut _ _ _ (show x ≠ y from fun e => hy (e ▸ hx))]
    refine eq.trans_lt ?_
    have pos := h ∅ (by simp)
    simp only [show contrast (f i) (f j) ∅ = 0 by simp [contrast]] at pos
    exact (ENNReal.ofReal_lt_ofReal_iff pos).mpr (h _ (by simp [merge]))

end InformationInheritance
