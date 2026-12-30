import InformationInheritance.Divergence

/-! Total variation and the exact price of a common lower bound on state masses. -/
namespace InformationInheritance
open scoped ENNReal Classical
open Finset
universe u
variable {S : Type u}

/-- Total variation as the supremum of absolute differences in event probability.
The two truncated differences implement absolute difference on extended nonnegative reals. -/
noncomputable def tv (p q : PMF S) : ℝ≥0∞ :=
  ⨆ E : Set S, (p.toOuterMeasure E - q.toOuterMeasure E) ⊔
    (q.toOuterMeasure E - p.toOuterMeasure E)

/-- Event preimages give data processing. Singleton events separate discrete laws. -/
noncomputable def variation : Divergence.{u} where
  score := tv
  zero_iff := by
    intro X p q
    constructor
    · intro h
      apply PMF.ext
      intro x
      have b := (le_iSup (fun E : Set X => (p.toOuterMeasure E - q.toOuterMeasure E) ⊔
        (q.toOuterMeasure E - p.toOuterMeasure E)) {x}).trans h.le
      rw [sup_le_iff] at b
      simp only [PMF.toOuterMeasure_apply_singleton, nonpos_iff_eq_zero,
        tsub_eq_zero_iff_le] at b
      exact le_antisymm b.1 b.2
    · rintro rfl
      simp [tv]
  map_le := by
    intro X Y g p q
    unfold tv
    apply iSup_le
    intro E
    simp only [PMF.toOuterMeasure_map_apply]
    exact le_iSup_of_le (g ⁻¹' E) le_rfl

variable [Fintype S] {ε : ℝ≥0∞}

/-- The excess above a common floor has total mass one minus the floor budget. -/
theorem excess (p : PMF S) (hp : ∀ x, ε ≤ p x) :
    ∑ x, (p x - ε) = 1 - Fintype.card S * ε := by
  have total : (Fintype.card S : ℝ≥0∞) * ε + ∑ x, (p x - ε) = 1 := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
    simpa only [add_tsub_cancel_of_le (hp _), tsum_fintype] using p.tsum_coe
  have fin : (Fintype.card S : ℝ≥0∞) * ε ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans total.le)
  exact (ENNReal.add_sub_cancel_left fin).symm.trans (by rw [total])

/-- No event can separate two floor-constrained priors by more than their excess mass. -/
private theorem event_bound (p q : PMF S) (hp : ∀ x, ε ≤ p x) (hq : ∀ x, ε ≤ q x)
    (E : Set S) : p.toOuterMeasure E - q.toOuterMeasure E ≤ 1 - Fintype.card S * ε := by
  rw [tsub_le_iff_right, ← excess p hp, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
    tsum_fintype, tsum_fintype, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases h : x ∈ E
  · simp only [Set.indicator_of_mem h]
    exact (tsub_add_cancel_of_le (hp x)).symm.le.trans (add_le_add_left (hq x) _)
  · simp [h]

/-- Every deterministic reading obeys the same total variation ceiling. -/
theorem tv_ceiling (a : Observation.{u,u} S) (p q : PMF S)
    (hp : ∀ x, ε ≤ p x) (hq : ∀ x, ε ≤ q x) :
    tv (a.law p) (a.law q) ≤ 1 - Fintype.card S * ε := by
  refine (variation.map_le a.read p q).trans ?_
  exact iSup_le fun E => sup_le (event_bound p q hp hq E) (event_bound q p hq hp E)

/-- Assign the floor everywhere and all remaining mass to the selected state. -/
noncomputable def probe (h : Fintype.card S * ε ≤ 1) (x : S) : PMF S :=
  PMF.ofFintype (fun z => ε + if z = x then 1 - Fintype.card S * ε else 0) (by
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', if_pos (mem_univ x)]
    exact add_tsub_cancel_of_le h)

/-- The probes respect the prescribed minimum mass. -/
theorem probe_floor (h : Fintype.card S * ε ≤ 1) (x z : S) : ε ≤ probe h x z :=
  le_self_add

/-- Changing labels simply permutes the family of probes. -/
theorem probe_symmetric (h : Fintype.card S * ε ≤ 1) :
    SymmetricFamily (probe (S := S) h) := by
  intro i e
  exact ⟨e i, fun z => by simp [probe]⟩

/-- Each reading receives its baseline mass plus the excess if it contains the selected state. -/
private theorem probe_law (a : Observation.{u,u} S) (h : Fintype.card S * ε ≤ 1)
    (x : S) (b : a.Output) :
    a.law (probe h x) b = (∑ z, if b = a.read z then ε else 0) +
      if b = a.read x then 1 - Fintype.card S * ε else 0 := by
  rw [law_apply, tsum_fintype]
  let w := 1 - Fintype.card S * ε
  have step (z : S) : (if b = a.read z then probe h x z else 0) =
      (if b = a.read z then ε else 0) + (if z = x then (if b = a.read x then w else 0) else 0) := by
    by_cases e : z = x
    · subst z
      by_cases hb : b = a.read x <;> simp [probe, hb, w]
    · simp [probe, e]
  simp only [step, sum_add_distrib, sum_ite_eq', mem_univ, if_true, w]

/-- Distinct readings separate their two canonical probes by the entire available mass. -/
theorem probe_separation (a : Observation.{u,u} S) (h : Fintype.card S * ε ≤ 1)
    {x y : S} (ha : a.read x ≠ a.read y) :
    tv (a.law (probe h x)) (a.law (probe h y)) = 1 - Fintype.card S * ε := by
  refine le_antisymm (tv_ceiling a _ _ (probe_floor h x) (probe_floor h y)) ?_
  unfold tv
  apply le_iSup_of_le {a.read x}
  apply le_sup_of_le_left
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton]
  have fin := (a.law (probe h y)).apply_ne_top (a.read x)
  rw [probe_law, if_neg ha, add_zero] at fin
  rw [probe_law, probe_law, if_pos rfl, if_neg ha, add_zero, ENNReal.add_sub_cancel_left fin]

/-- The same probes attain the ceiling for every failed refinement, while
the less discriminating reading has identical laws on the witnessing pair. -/
theorem sharp_gap (a b : Observation.{u,u} S) (h : Fintype.card S * ε ≤ 1)
    (fail : ¬ access a ≤ access b) :
    ∃ x y : S, b.law (probe h x) = b.law (probe h y) ∧
      tv (a.law (probe h x)) (a.law (probe h y)) = 1 - Fintype.card S * ε := by
  rw [access_le_iff] at fail
  push_neg at fail
  obtain ⟨x,y,hb,ha⟩ := fail
  refine ⟨x,y,PMF.ext (fun z => by rw [probe_law, probe_law, hb]),
    probe_separation a h ha⟩

/-- At a saturated floor every pair has identical output laws at every scale. -/
theorem saturated_laws (a : Observation.{u,u} S) (p q : PMF S)
    (hp : ∀ x, ε ≤ p x) (hq : ∀ x, ε ≤ q x) (h : Fintype.card S * ε = 1) :
    a.law p = a.law q := by
  apply (variation.zero_iff _ _).mp
  exact nonpos_iff_eq_zero.mp ((tv_ceiling a p q hp hq).trans (by rw [h, tsub_self]))

/-- Below saturation, testing these numerical gaps recovers the original order. -/
theorem probe_tests (h : Fintype.card S * ε < 1) :
    Tests variation (probe (S := S) h.le) := by
  intro a b
  constructor
  · intro hab i j
    exact (access_le_iff_score variation a b).mp hab _ _
  · intro ht
    by_contra fail
    obtain ⟨x,y,e,gap⟩ := sharp_gap a b h.le fail
    have le := ht x y
    rw [(variation.zero_iff _ _).mpr e] at le
    exact (not_lt_of_ge le) (show 0 < tv _ _ by rw [gap]; exact tsub_pos_of_lt h)

omit [Fintype S] in
/-- Total variation obeys the triangle inequality by comparing each event separately. -/
theorem tv_triangle (p q r : PMF S) : tv p r ≤ tv p q + tv q r := by
  unfold tv
  apply iSup_le
  intro E
  refine le_trans ?_ (add_le_add (le_iSup _ E) (le_iSup _ E))
  apply sup_le
  · exact tsub_le_tsub_add_tsub.trans
      (add_le_add le_sup_left le_sup_left)
  · rw [add_comm]
    exact tsub_le_tsub_add_tsub.trans
      (add_le_add le_sup_right le_sup_right)

omit [Fintype S] in
/-- Perturbing both priors changes an observed distance by at most the sum
of the input errors. Interchanging the pairs gives the reverse bound. -/
theorem tv_stability (a : Observation.{u,u} S) (p q p' q' : PMF S) :
    tv (a.law p) (a.law q) ≤ tv p p' + (tv (a.law p') (a.law q') + tv q' q) :=
  (tv_triangle _ (a.law p') _).trans (add_le_add (variation.map_le a.read p p')
    ((tv_triangle _ (a.law q') _).trans (add_le_add le_rfl (variation.map_le a.read q' q))))

end InformationInheritance
