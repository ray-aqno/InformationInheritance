import InformationInheritance.Margin

/-! A finite, full-support separation between TV and equality-only tests. -/
namespace InformationInheritance
open scoped ENNReal Classical
namespace Example

/-- A three-state probe with off-diagonal mass r. -/
noncomputable def row (r : ℝ) (_h : 0 ≤ r) (k : 3*r ≤ 1) (i : Fin 3) : PMF (Fin 3) :=
  probe (ε := ENNReal.ofReal r) (by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by simpa using k)) i
/-- The selected coordinate receives the complement of the other two masses. -/
theorem row_apply (r : ℝ) (h : 0 ≤ r) (k : 3*r ≤ 1) (i j : Fin 3) :
    row r h k i j = ENNReal.ofReal (if j = i then r + (1 - 3*r) else r) := by
  simp only [row,probe,PMF.ofFintype_apply,Fintype.card_fin]
  split
  · rw [ENNReal.ofReal_add h (sub_nonneg.mpr k), ENNReal.ofReal_sub _ (by positivity),
      ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · rw [add_zero]

/-- Only the first probe has its off-diagonal mass raised. -/
noncomputable def skew (i : Fin 3) :=
  if i = 0 then row (1/8) (by norm_num) (by norm_num) i
  else row (1/10) (by norm_num) (by norm_num) i

/-- All entries are positive and bounded below by one tenth. -/
theorem skew_floor (i j : Fin 3) : ENNReal.ofReal (1/10) ≤ skew i j := by
  unfold skew
  split
  · exact (ENNReal.ofReal_le_ofReal (by norm_num : (1:ℝ)/10 ≤ 1/8)).trans (probe_floor _ _ _)
  · exact probe_floor _ _ _

/-- The distinguished probe is still close enough to guarantee a positive margin. -/
theorem skew_margin : Margin skew (ENNReal.ofReal (1/2)) := by
  have h : (Fintype.card (Fin 3) : ℝ≥0∞) * ENNReal.ofReal (1/10) ≤ 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  apply (probe_margin h le_rfl).perturb (δ := ENNReal.ofReal (1/20))
  · intro i
    rw [tv_swap]
    have heavy : ENNReal.ofReal (13/20) ≤ skew i i - ENNReal.ofReal (1/10) := by
      apply ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      unfold skew
      split <;> rw [row_apply, if_pos rfl] <;> apply ENNReal.ofReal_le_ofReal <;> norm_num
    apply (near_probe h _ (skew_floor i) i heavy).trans
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_sub _ (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Reading the mass at state two identifies the probe. Therefore equality
tests cannot witness the merge of states zero and one. -/
theorem skew_not_universal : ¬ Universal skew := by
  intro hu
  obtain ⟨i,j,ne,eq⟩ := hu.coversPairs 0 1 (by decide)
  have e := eq 2 (by decide) (by decide)
  apply ne
  have inj : Function.Injective (fun i => skew i 2) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | skip
    all_goals
      simp +decide [skew, row_apply] at hab
    all_goals
      rw [ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at hab
      norm_num at hab
  exact congrArg skew (inj e)

/-- A fixed total variation comparison can recover all refinements even
when equality-only tests with the same full-support probes cannot. -/
theorem separation : Tests variation skew ∧ ¬ Universal skew :=
  ⟨skew_margin.tests (ENNReal.ofReal_pos.mpr (by norm_num)),skew_not_universal⟩

end Example
end InformationInheritance
