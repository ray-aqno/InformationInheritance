import InformationInheritance.Variation

/-! Uniform margins for deterministic comparisons. No permutation closure is assumed. -/
namespace InformationInheritance
open scoped ENNReal Classical
open Finset
universe u v
variable {S : Type u} {I : Type v} {ε γ : ℝ≥0∞}

/-- Every failed comparison has a pair of probes with at least this additive advantage. -/
def Margin (f : I → PMF S) (γ : ℝ≥0∞) : Prop :=
  ∀ a b : Observation.{u,u} S, ¬ access a ≤ access b →
    ∃ i j, γ + tv (b.law (f i)) (b.law (f j)) ≤ tv (a.law (f i)) (a.law (f j))

variable [Fintype S] {f : I → PMF S}

/-- Any positive uniform gap detects all failures through numerical comparison. -/
theorem Margin.tests (hm : Margin f γ) (pos : 0 < γ) : Tests variation f := by
  intro a b
  refine ⟨fun h i j => (access_le_iff_score variation a b).mp h _ _, ?_⟩
  intro ht
  by_contra fail
  obtain ⟨i,j,h⟩ := hm a b fail
  have fin : tv (b.law (f i)) (b.law (f j)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((tv_ceiling b _ _ (fun _ => bot_le)
      (fun _ => bot_le)).trans tsub_le_self)
  exact (not_le_of_gt pos) ((ENNReal.add_le_add_iff_right fin).mp
    ((h.trans (ht i j)).trans (zero_add _).symm.le))

/-- Each event of a single-state indicator has gap bounded by one of the
two excess masses at that state, including when the event is its complement. -/
theorem indicator_bound (x y : S) (p q : PMF S) (hp : ε ≤ p x) (hq : ε ≤ q x)
    (E : Set S) :
    let a : Observation.{u,u} S := ⟨S, fun z => if z = x then x else y⟩
    (a.law p).toOuterMeasure E - (a.law q).toOuterMeasure E ≤ (p x - ε) ⊔ (q x - ε) := by
  let r (z : S) := if z = x then x else y
  have splitMass (m : PMF S) : (m.map r).toOuterMeasure E =
      (if y ∈ E then 1 - m x else 0) + (if x ∈ E then m x else 0) := by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype,
      ← sum_erase_add _ _ (mem_univ x)]
    have rest : ∑ z ∈ univ.erase x, m z = 1 - m x := by
      have t := sum_erase_add univ (fun z => m z) (mem_univ x)
      rw [← tsum_fintype, m.tsum_coe, add_comm] at t
      exact (ENNReal.add_sub_cancel_left (m.apply_ne_top x)).symm.trans (by rw [t])
    rw [← rest]
    congr 1
    · rw [ite_sum_zero]
      apply sum_congr rfl
      intro z hz
      simp [Set.indicator, r, (mem_erase.mp hz).1]
    · simp [Set.indicator, r]
  change (p.map r).toOuterMeasure E - (q.map r).toOuterMeasure E ≤ _
  rw [splitMass, splitMass]
  by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;>
    simp only [hx,hy, if_true, if_false, zero_add, add_zero,
      tsub_add_cancel_of_le (p.coe_le_one x), tsub_add_cancel_of_le (q.coe_le_one x),
      tsub_self, zero_le, true_or]
  · exact le_sup_of_le_left (tsub_le_tsub_left hq _)
  · apply le_sup_of_le_right
    rw [tsub_le_iff_right, add_comm, tsub_le_iff_right, add_assoc]
    exact (tsub_add_cancel_of_le (q.coe_le_one x)).symm.le.trans
      (add_le_add_left ((tsub_add_cancel_of_le hq).symm.le.trans (add_le_add_left hp _)) _)

/-- Every state must receive at least the margin in residual mass from some probe. -/
theorem Margin.heavy [Nontrivial S] (hm : Margin f γ) (floor : ∀ i z, ε ≤ f i z)
    (x : S) : ∃ i, γ ≤ f i x - ε := by
  obtain ⟨y,hy⟩ := exists_ne x
  let a : Observation.{u,u} S := ⟨S, fun z => if z = x then x else y⟩
  let b : Observation.{u,u} S := ⟨S,fun _ => y⟩
  have fail : ¬ access a ≤ access b := by
    intro h
    have e := (access_le_iff a b).mp h y x rfl
    simp [a,hy] at e
  obtain ⟨i,j,h⟩ := hm a b fail
  have bound : γ ≤ (f i x - ε) ⊔ (f j x - ε) := by
    refine (le_self_add.trans h).trans (iSup_le fun E => sup_le
      (indicator_bound x y _ _ (floor i x) (floor j x) E) ?_)
    rw [sup_comm]
    exact indicator_bound x y _ _ (floor j x) (floor i x) E
  rcases le_max_iff.mp bound with h|h
  · exact ⟨i,h⟩
  · exact ⟨j,h⟩

/-- Above half the available mass, the witnesses for different states are distinct. -/
theorem Margin.card_le [Nontrivial S] [Fintype I] (hm : Margin f γ)
    (floor : ∀ i z, ε ≤ f i z) (large : 1 - Fintype.card S * ε < γ + γ) :
    Fintype.card S ≤ Fintype.card I := by
  choose w hw using hm.heavy floor
  apply Fintype.card_le_of_injective w
  intro x y eq
  by_contra ne
  have h := hw x
  rw [eq] at h
  apply (not_le_of_gt large)
  rw [← excess _ (floor (w y))]
  apply (add_le_add h (hw y)).trans
  rw [← sum_pair (f := fun z => f (w y) z - ε) ne]
  exact sum_le_sum_of_subset (subset_univ _)

/-- The canonical probes attain every feasible margin, with no symmetry hypothesis. -/
theorem probe_margin (h : Fintype.card S * ε ≤ 1) (hg : γ ≤ 1 - Fintype.card S * ε) :
    Margin (probe (S := S) h) γ := by
  intro a b fail
  obtain ⟨x,y,e,d⟩ := sharp_gap a b h fail
  refine ⟨x,y,?_⟩
  have z : tv (b.law (probe h x)) (b.law (probe h y)) = 0 := (variation.zero_iff _ _).mpr e
  rwa [z,add_zero,d]

/-- If two laws share a lower envelope, only the remaining mass can separate them. -/
private theorem shared_mass (p q : PMF S) (r : S → ℝ≥0∞)
    (hp : ∀ z, r z ≤ p z) (hq : ∀ z, r z ≤ q z) (E : Set S) :
    p.toOuterMeasure E - q.toOuterMeasure E ≤ 1 - ∑ z, r z := by
  have total : (∑ z, r z) + ∑ z, (p z - r z) = 1 := by
    rw [← sum_add_distrib]
    simpa only [add_tsub_cancel_of_le (hp _), tsum_fintype] using p.tsum_coe
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans total.le)
  have eq := (ENNReal.add_sub_cancel_left fin (b := ∑ z, (p z - r z))).symm
  rw [total] at eq
  rw [← eq, tsub_le_iff_right, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
    tsum_fintype, tsum_fintype, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases h : x ∈ E
  · simp only [Set.indicator_of_mem h]
    exact (tsub_add_cancel_of_le (hp x)).symm.le.trans (add_le_add_left (hq x) _)
  · simp [h]

/-- A large excess at x places the prior close to the canonical probe at x. -/
theorem near_probe (h : Fintype.card S * ε ≤ 1) (p : PMF S) (hp : ∀ z, ε ≤ p z)
    (x : S) (hx : γ ≤ p x - ε) :
    tv p (probe h x) ≤ 1 - Fintype.card S * ε - γ := by
  let r (z : S) := ε + if z = x then γ else 0
  have bound : γ ≤ 1 - Fintype.card S * ε := by
    rw [← excess p hp]
    exact hx.trans (single_le_sum (f := fun z => p z - ε) (fun _ _ => bot_le) (mem_univ x))
  have l (z) : r z ≤ p z := by
    by_cases e : z = x
    · subst z
      simpa [r,add_tsub_cancel_of_le (hp x)] using add_le_add_left hx ε
    · simpa [r,e] using hp z
  have k (z) : r z ≤ probe h x z := by
    by_cases e : z = x <;> simp [r,probe,e,bound]; exact add_le_add_left bound ε
  have eq : ∑ z, r z = Fintype.card S * ε + γ := by
    simp [r,sum_add_distrib,nsmul_eq_mul]
  rw [tsub_tsub, ← eq]
  exact iSup_le fun E => sup_le (shared_mass _ _ r l k E) (shared_mass _ _ r k l E)

/-- Every robust family approaches each canonical probe within the margin deficit. -/
theorem Margin.stable [Nontrivial S] (hm : Margin f γ) (floor : ∀ i z, ε ≤ f i z)
    (h : Fintype.card S * ε ≤ 1) (x : S) :
    ∃ i, tv (f i) (probe h x) ≤ 1 - Fintype.card S * ε - γ := by
  obtain ⟨i,hi⟩ := hm.heavy floor x
  exact ⟨i,near_probe h _ (floor i) x hi⟩

/-- At the optimal gap a family must contain the canonical set, and this suffices. -/
theorem optimal_iff [Nontrivial S] (floor : ∀ i z, ε ≤ f i z) (h : Fintype.card S * ε ≤ 1) :
    Margin f (1 - Fintype.card S * ε) ↔ Set.range (probe (S := S) h) ⊆ Set.range f := by
  constructor
  · rintro hm _ ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := hm.stable floor h x
    rw [tsub_self] at hi
    exact ⟨i,(variation.zero_iff _ _).mp (nonpos_iff_eq_zero.mp hi)⟩
  · intro sub a b fail
    obtain ⟨x,y,he⟩ := probe_margin h le_rfl a b fail
    obtain ⟨i,hi⟩ := sub (Set.mem_range_self x)
    obtain ⟨j,hj⟩ := sub (Set.mem_range_self y)
    exact ⟨i,j,by rwa [hi,hj]⟩

omit [Fintype S] in
/-- Total variation is symmetric because both event differences are included. -/
theorem tv_swap (p q : PMF S) : tv p q = tv q p := by
  unfold tv
  exact iSup_congr fun _ => sup_comm _ _

/-- If each probe moves by at most δ, at most four times δ is lost from a margin. -/
theorem Margin.perturb {g : I → PMF S} {δ η : ℝ≥0∞} (hm : Margin f γ)
    (close : ∀ i, tv (f i) (g i) ≤ δ) (budget : η + (δ + δ) + (δ + δ) ≤ γ) :
    Margin g η := by
  intro a b fail
  obtain ⟨i,j,h⟩ := hm a b fail
  have bound (c : Observation.{u,u} S) (p q r s : PMF S)
      (l : tv p r ≤ δ) (k : tv s q ≤ δ) :
      tv (c.law p) (c.law q) ≤ tv (c.law r) (c.law s) + (δ + δ) := by
    apply (tv_stability c p q r s).trans
    rw [← add_assoc, add_comm (tv p r), add_assoc]
    exact add_le_add_left (add_le_add l k) _
  have hb := bound b (g i) (g j) (f i) (f j) (by rw [tv_swap]; exact close i) (close j)
  have ha := bound a (f i) (f j) (g i) (g j) (close i) (by rw [tv_swap]; exact close j)
  have fin : γ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((le_self_add.trans h).trans ((tv_ceiling a _ _ (fun _ => bot_le) (fun _ => bot_le)).trans
      tsub_le_self))
  have fd : δ + δ ≠ ⊤ := ne_top_of_le_ne_top fin (le_add_self.trans budget)
  refine ⟨i,j,(ENNReal.add_le_add_iff_right fd).mp ?_⟩
  apply le_trans (add_le_add_right (add_le_add_left hb η) _)
  apply le_trans _ (h.trans ha)
  apply le_trans _ (add_le_add_right budget _)
  exact le_of_eq (by ac_rfl)

end InformationInheritance
