import InformationInheritance.Geometry

/-! Location and performance of families close to the floor-constrained vertices. -/
namespace InformationInheritance
open Finset
open scoped ENNReal Classical
universe u v
variable {S : Type u} {I : Type v} [Fintype S] {ε γ δ : ℝ≥0∞} {f : I → PMF S}

/-- The distance to a vertex is exactly the residual mass placed elsewhere. -/
theorem vertex_distance (h : Fintype.card S * ε ≤ 1) (p : PMF S)
    (hp : ∀ z, ε ≤ p z) (x : S) :
    tv p (probe h x) = 1 - Fintype.card S * ε - (p x - ε) := by
  apply le_antisymm (near_probe h p hp x le_rfl)
  unfold tv
  apply le_iSup_of_le {x}
  apply le_sup_of_le_right
  rw [PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_apply_singleton]
  have fe := ne_top_of_le_ne_top (p.apply_ne_top x) (hp x)
  have eq : probe h x x = ε + (1 - Fintype.card S * ε) := by simp [probe]
  rw [eq,tsub_le_iff_right]
  apply (ENNReal.add_le_add_iff_left fe).mp
  rw [add_left_comm ε, add_tsub_cancel_of_le (hp x)]
  exact le_tsub_add

/-- Above half the maximum, every minimum-size design has a unique matching
of states to rows carrying at least the required excess mass. -/
theorem Margin.unique_matching [Nontrivial S] [Fintype I] (hm : Margin f γ)
    (floor : ∀ i z, ε ≤ f i z) (size : Fintype.card S = Fintype.card I)
    (large : 1 - Fintype.card S * ε < γ + γ) :
    ∃! e : S ≃ I, ∀ x, γ ≤ f (e x) x - ε := by
  have unique (i : I) (x y : S) (hx : γ ≤ f i x - ε) (hy : γ ≤ f i y - ε) : x = y := by
    by_contra ne
    apply (not_le_of_gt large)
    rw [← excess _ (floor i)]
    apply (add_le_add hx hy).trans
    rw [← sum_pair (f := fun z => f i z - ε) ne]
    exact sum_le_sum_of_subset (subset_univ _)
  choose w hw using hm.heavy floor
  have bij : Function.Bijective w := (Fintype.bijective_iff_injective_and_card w).mpr
    ⟨fun x y eq => unique (w y) x y (eq ▸ hw x) (hw y),size⟩
  refine ⟨Equiv.ofBijective w bij,hw,?_⟩
  intro e he
  apply Equiv.ext
  intro x
  obtain ⟨y,hy⟩ := bij.2 (e x)
  have eq := unique (e x) x y (he x) (hy ▸ hw y)
  exact hy.symm.trans (congrArg w eq.symm)

/-- When a reading merges the two selected states, its event probabilities
share a baseline plus the selected mass. Only the remaining slack can differ. -/
private theorem merged_event (b : Observation.{u,u} S) (x y : S) (e : b.read x = b.read y)
    (p q : PMF S) (hp : ∀ z, ε ≤ p z) (hq : ∀ z, ε ≤ q z)
    (px : γ ≤ p x - ε) (qy : γ ≤ q y - ε) (E : Set b.Output) :
    (b.law p).toOuterMeasure E - (b.law q).toOuterMeasure E ≤ 1 - Fintype.card S * ε - γ := by
  let r (i z : S) := ε + if z = i then γ else 0
  let A := b.read ⁻¹' E
  have lower (m : PMF S) (hm : ∀ z, ε ≤ m z) (i : S) (hi : γ ≤ m i - ε) (z) :
      r i z ≤ m z := by
    by_cases hz : z = i
    · subst z
      simpa [r,add_tsub_cancel_of_le (hm i)] using add_le_add_left hi ε
    · simpa [r,hz] using hm z
  have l := lower p hp x px
  have k := lower q hq y qy
  have base (i : S) : ∑ z, A.indicator (r i) z =
      (∑ z, A.indicator (fun _ => ε) z) + if b.read i ∈ E then γ else 0 := by
    have part (z) : A.indicator (r i) z = A.indicator (fun _ => ε) z +
        if z = i then (if b.read i ∈ E then γ else 0) else 0 := by
      by_cases hz : z = i
      · subst z
        by_cases hi : b.read i ∈ E <;> simp [A,Set.indicator,r,hi]
      · simp [Set.indicator,r,hz]
    simp only [part,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  have total : (Fintype.card S * ε + γ) + ∑ z, (p z - r x z) = 1 := by
    have eq : ∑ z, r x z = Fintype.card S * ε + γ := by simp [r,sum_add_distrib,nsmul_eq_mul]
    rw [← eq, ← sum_add_distrib]
    simpa only [add_tsub_cancel_of_le (l _),tsum_fintype] using p.tsum_coe
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans total.le)
  have rest := (ENNReal.add_sub_cancel_left fin (b := ∑ z, (p z - r x z))).symm
  rw [total] at rest
  rw [tsub_tsub,← rest,tsub_le_iff_right,Observation.law,Observation.law,
    PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_apply,
    PMF.toOuterMeasure_apply,tsum_fintype,tsum_fintype]
  apply le_trans (b := (∑ z, (p z - r x z)) + ∑ z, A.indicator (r x) z)
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro z _
    by_cases hz : z ∈ A
    · exact le_of_eq (by simp [A] at hz; simp [A,hz,tsub_add_cancel_of_le (l z)])
    · change A.indicator _ z ≤ _
      simp [hz]
  · rw [base,e,← base]
    exact add_le_add_left (sum_le_sum fun z _ => by
      by_cases hz : z ∈ A <;> simp [A] at hz <;> simp [A,hz,k z]) _

/-- A row within δ of each canonical vertex guarantees any gap γ with
γ + 3δ ≤ t. The merged reading costs only δ because of the shared floor. -/
theorem margin_of_cover (floor : ∀ i z, ε ≤ f i z) (h : Fintype.card S * ε ≤ 1)
    (cover : ∀ x, ∃ i, tv (f i) (probe h x) ≤ δ)
    (budget : γ + δ + (δ + δ) ≤ 1 - Fintype.card S * ε) : Margin f γ := by
  let t := 1 - Fintype.card S * ε
  have fin : t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have fd : δ + δ ≠ ⊤ := ne_top_of_le_ne_top fin (le_add_self.trans budget)
  have le : δ ≤ t := le_self_add.trans (le_add_self.trans budget)
  have heavy (i x) (hi : tv (f i) (probe h x) ≤ δ) : t - δ ≤ f i x - ε := by
    rw [vertex_distance h _ (floor i)] at hi
    exact tsub_le_iff_right.mpr (by rw [add_comm]; exact tsub_le_iff_right.mp hi)
  intro a b fail
  rw [access_le_iff] at fail
  push_neg at fail
  obtain ⟨x,y,hb,ha⟩ := fail
  obtain ⟨i,hi⟩ := cover x
  obtain ⟨j,hj⟩ := cover y
  have merged : tv (b.law (f i)) (b.law (f j)) ≤ δ := by
    apply le_trans _ (ENNReal.sub_sub_cancel fin le).le
    exact iSup_le fun E => sup_le
      (merged_event b x y hb _ _ (floor i) (floor j) (heavy i x hi) (heavy j y hj) E)
      (merged_event b y x hb.symm _ _ (floor j) (floor i) (heavy j y hj) (heavy i x hi) E)
  have lower := tv_stability a (probe h x) (probe h y) (f i) (f j)
  rw [probe_separation a h ha,tv_swap (probe h x),← add_assoc,
    add_comm (tv (f i) (probe h x)),add_assoc] at lower
  refine ⟨i,j,(ENNReal.add_le_add_iff_right fd).mp ?_⟩
  exact (add_le_add_right (add_le_add_left merged γ) _).trans
    (budget.trans (lower.trans (add_le_add_left (add_le_add hi hj) _)))

/-- A coordinate-only sufficient test. It avoids enumerating cuts and merges.
Each column needs a row within δ of its largest permitted coordinate. -/
theorem margin_of_columns (floor : ∀ i z, ε ≤ f i z) (h : Fintype.card S * ε ≤ 1)
    (columns : ∀ x, ∃ i, 1 - Fintype.card S * ε ≤ δ + (f i x - ε))
    (budget : γ + δ + (δ + δ) ≤ 1 - Fintype.card S * ε) : Margin f γ := by
  apply margin_of_cover floor h _ budget
  intro x
  obtain ⟨i,hi⟩ := columns x
  exact ⟨i,by rw [vertex_distance h _ (floor i)]; exact tsub_le_iff_right.mpr hi⟩

end InformationInheritance
