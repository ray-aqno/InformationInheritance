import InformationInheritance.NearOptimal
import InformationInheritance.Boundary

/-! A four-state family attaining the factor-three bound. -/
namespace InformationInheritance.Four
open scoped ENNReal Classical
abbrev State := Fin 4

/-- Parameters for the four-state example. The available mass is 1 − 4ε. -/
structure Params where
  ε : ℝ
  δ : ℝ
  floor : 0 ≤ ε
  radius : 0 ≤ δ
  feasible : 3 * δ ≤ 1 - 4 * ε

variable (a : Params)

/-- The first two probes move δ to opposite sides of the critical cut. -/
def weight (i z : State) : ℝ :=
  a.ε + (if z = i then 1 - 4*a.ε - (if i < 2 then a.δ else 0) else 0) +
    if i < 2 ∧ z.val = i.val + 2 then a.δ else 0

/-- Every entry respects the floor. -/
theorem min_weight (i z : State) : a.ε ≤ weight a i z := by
  unfold weight
  split_ifs <;> linarith [a.feasible,a.radius]

/-- Each row is a probability distribution. -/
noncomputable def row (i : State) : PMF State :=
  PMF.ofFintype (fun z => ENNReal.ofReal (weight a i z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => a.floor.trans (min_weight a i z)),
      Fin.sum_univ_four, ← ENNReal.ofReal_one]
    congr 1
    fin_cases i <;> simp +decide [weight] <;> ring)

/-- Real coordinates recover the specified weights. -/
theorem coord (i z : State) : ((row a i) z).toReal = weight a i z :=
  ENNReal.toReal_ofReal (a.floor.trans (min_weight a i z))

/-- The floor plus the residual budget is one. -/
theorem budget : (Fintype.card State : ℝ≥0∞) * ENNReal.ofReal a.ε ≤ 1 := by
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  norm_num [State]
  linarith [a.feasible,a.radius]

/-- Distance to the selected vertex is δ for the first two rows, zero otherwise. -/
theorem distance (i x : State) :
    tv (row a i) (probe (budget a) x) = ENNReal.ofReal (1 - 3*a.ε - weight a i x) := by
  rw [vertex_distance (budget a) _ (fun z => ENNReal.ofReal_le_ofReal (min_weight a i z))]
  change _ - (ENNReal.ofReal _ - _) = _
  rw [← ENNReal.ofReal_sub _ a.floor, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (mul_nonneg (by positivity) a.floor),
    ← ENNReal.ofReal_sub _ (sub_nonneg.mpr (min_weight a i x))]
  congr 1
  norm_num [State]
  ring

/-- The largest nearest-row distance over the four vertices is exactly δ. -/
theorem exact_radius : IsLeast {r : ℝ≥0∞ | ∀ x, ∃ i, tv (row a i) (probe (budget a) x) ≤ r}
    (ENNReal.ofReal a.δ) := by
  constructor
  · intro x
    refine ⟨x,?_⟩
    rw [distance]
    apply ENNReal.ofReal_le_ofReal
    unfold weight
    split_ifs <;> first | contradiction | linarith [a.radius]
  · intro r hr
    obtain ⟨i,hi⟩ := hr 0
    rw [distance] at hi
    apply le_trans _ hi
    apply ENNReal.ofReal_le_ofReal
    fin_cases i <;> simp +decide [weight] <;> linarith [a.feasible,a.radius]

/-- The general covering estimate gives the claimed lower bound. -/
theorem attained : Margin (row a) (ENNReal.ofReal (1 - 4*a.ε - 3*a.δ)) := by
  apply margin_of_cover (fun i z => ENNReal.ofReal_le_ofReal (min_weight a i z))
    (budget a) (exact_radius a).1
  have g := sub_nonneg.mpr a.feasible
  rw [← ENNReal.ofReal_add g a.radius,← ENNReal.ofReal_add a.radius a.radius,
    ← ENNReal.ofReal_add (add_nonneg g a.radius) (add_nonneg a.radius a.radius),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (mul_nonneg (by positivity) a.floor)]
  apply ENNReal.ofReal_le_ofReal
  norm_num [State]
  linarith

/-- One cut suffices for the upper bound. For each row pair, a permitted
merged event absorbs all but at most the claimed gap. -/
private theorem witness (i j : State) :
    ∃ E : Set State, (0 ∈ E ↔ 1 ∈ E) ∧
      |contrast (row a i) (row a j) {0,3}| ≤
      1 - 4*a.ε - 3*a.δ + contrast (row a i) (row a j) E := by
  have base (E : Set State) (e : 0 ∈ E ↔ 1 ∈ E) :
      ∃ F : Set State, (0 ∈ F ↔ 1 ∈ F) ∧
        contrast (row a i) (row a j) F = |contrast (row a i) (row a j) E| := by
    rcases le_total 0 (contrast (row a i) (row a j) E) with h|h
    · exact ⟨E,e,(abs_of_nonneg h).symm⟩
    · exact ⟨Eᶜ,not_congr e,by rw [contrast_compl,abs_of_nonpos h]⟩
  let K := 1 - 4*a.ε - 3*a.δ
  let d := contrast (row a i) (row a j)
  suffices H : |d {0,3}| ≤ K + |d {2}| ∨ |d {0,3}| ≤ K + |d {3}| by
    rcases H with h|h
    · obtain ⟨F,e,he⟩ := base {2} (by simp +decide)
      exact ⟨F,e,by rw [he]; exact h⟩
    · obtain ⟨F,e,he⟩ := base {3} (by simp +decide)
      exact ⟨F,e,by rw [he]; exact h⟩
  have hg : 0 ≤ K := sub_nonneg.mpr a.feasible
  have aux (r s t : ℝ) (hr : r ≤ K + s ∨ r ≤ K - s ∨ r ≤ K + t ∨ r ≤ K - t)
      (hn : -r ≤ K + s ∨ -r ≤ K - s ∨ -r ≤ K + t ∨ -r ≤ K - t) :
      |r| ≤ K + |s| ∨ |r| ≤ K + |t| := by
    rw [abs_eq_max_neg,← le_max_iff,max_le_iff]
    simp only [le_max_iff,abs_eq_max_neg, add_max, ← sub_eq_add_neg]
    tauto
  apply aux <;> clear base aux hg <;> unfold d K <;>
    fin_cases i <;> fin_cases j <;>
    simp +decide [contrast,Fin.sum_univ_four,coord,weight] <;>
    by_contra! bad <;> linarith [a.feasible,a.radius]

/-- The guaranteed margin is exactly t − 3δ. Thus no smaller universal
coefficient of the covering radius can replace three. -/
theorem sharp : IsGreatest {γ : ℝ≥0∞ | Margin (row a) γ}
    (ENNReal.ofReal (1 - 4*a.ε - 3*a.δ)) := by
  refine ⟨attained a,?_⟩
  intro γ h
  obtain ⟨i,j,le⟩ := (margin_iff_cuts _ _).mp h {0,3} 0 1 (by simp) (by simp +decide)
  obtain ⟨E,e,he⟩ := witness a i j
  rw [tv_cut _ _ _ (by decide : (0 : State) ≠ 1)] at le
  have bound := (add_le_add_left (merge_lower (row a i) (row a j) 0 1 E e) γ).trans
    (le.trans (ENNReal.ofReal_le_ofReal he))
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
    (bound.trans ENNReal.ofReal_add_le)

/-- At the radius t/3 even exact TV comparison misses a failure. -/
theorem endpoint (h : 3*a.δ = 1 - 4*a.ε) : ¬ Tests variation (row a) := by
  intro ht
  obtain ⟨i,j,lt⟩ := (tests_iff_cuts _ _).mp ht {0,3} 0 1 (by simp) (by simp +decide)
  change tv _ _ < tv _ _ at lt
  rw [tv_cut _ _ _ (by decide : (0 : State) ≠ 1)] at lt
  obtain ⟨E,e,he⟩ := witness a i j
  rw [h, sub_self, zero_add] at he
  exact (not_le_of_gt lt) ((ENNReal.ofReal_le_ofReal he).trans (merge_lower _ _ 0 1 E e))

end InformationInheritance.Four
