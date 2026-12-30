import InformationInheritance.Probability

/-! Universal families for comparing deterministic observations by equality of output laws. -/
namespace InformationInheritance

open Finset
open scoped ENNReal
open scoped Classical

universe u v
variable {S : Type u} {I : Type v}

/-- Only comparisons between members of this indexed family are available. -/
def Universal (f : I → PMF S) : Prop :=
  ∀ a b : Observation.{u,u} S, access a ≤ access b ↔
    ∀ i j, b.law (f i) = b.law (f j) → a.law (f i) = a.law (f j)

/-- The family permits a nonzero mass transfer for every pair of states. -/
def CoversPairs (f : I → PMF S) : Prop :=
  ∀ x y : S, x ≠ y → ∃ i j, f i ≠ f j ∧ ∀ z, z ≠ x → z ≠ y → f i z = f j z

/-- Merging just two states forces a universal family to witness their transfer. -/
theorem Universal.coversPairs [Fintype S] {f : I → PMF S} (hf : Universal f) : CoversPairs f := by
  intro x y hxy
  let a : Observation.{u,u} S := ⟨S, id⟩
  let b : Observation.{u,u} S := ⟨S, fun t => if t = y then x else t⟩
  have bad : ¬ access a ≤ access b := fun h =>
    hxy ((access_le_iff a b).mp h x y (by simp [b, hxy]))
  rw [hf a b] at bad
  push_neg at bad
  obtain ⟨i, j, he, hn⟩ := bad
  refine ⟨i, j, fun h => hn (congrArg a.law h), ?_⟩
  intro z hx hy
  have single (p : PMF S) : b.law p z = p z := by
    have test (t : S) : z = b.read t ↔ z = t := by
      by_cases ht : t = y
      · simp [b, ht, hx, hy]
      · simp [b, ht]
    simp [law_apply, test, tsum_fintype]
  rw [← single, ← single (f j), he]

variable [Fintype S] {p q : PMF S} {x y : S}

/-- Equal masses outside a pair force equality of the pair's total mass. -/
private theorem pair_sum (hxy : x ≠ y)
    (h : ∀ z, z ≠ x → z ≠ y → p z = q z) : p x + p y = q x + q y := by
  let s := (univ.erase y).erase x
  have total (r : PMF S) : (∑ z ∈ s, r z) + (r x + r y) = 1 := by
    rw [← add_assoc, sum_erase_add _ _ (show x ∈ univ.erase y by simp [hxy]),
      sum_erase_add _ _ (mem_univ y), ← tsum_fintype, r.tsum_coe]
  have same : ∑ z ∈ s, p z = ∑ z ∈ s, q z := by
    apply sum_congr rfl
    intro z hz
    exact h z (mem_erase.mp hz).1 (mem_erase.mp (mem_erase.mp hz).2).1
  apply (ENNReal.add_right_inj (ENNReal.sum_ne_top.mpr
    (show ∀ z ∈ s, p z ≠ ⊤ from fun z _ => p.apply_ne_top z))).mp
  rw [total, same, total]

/-- Each transfer has a unique increasing coordinate and a unique decreasing one. -/
private theorem directed {f : I → PMF S} (hf : CoversPairs f) (hxy : x ≠ y) :
    ∃ i j, f i x < f j x ∧ f j y < f i y ∧ ∀ z, z ≠ x → z ≠ y → f i z = f j z := by
  obtain ⟨i,j,ne,h⟩ := hf x y hxy
  have eq := pair_sum hxy h
  have flip {r t : PMF S} (e : r x + r y = t x + t y) (lt : r x < t x) : t y < r y := by
    by_contra! le
    exact (ne_of_lt ((ENNReal.add_lt_add_right (r.apply_ne_top y) lt).trans_le
      (add_le_add_left le _))) e
  rcases lt_trichotomy (f i x) (f j x) with lt|e|gt
  · exact ⟨i,j,lt,flip eq lt,h⟩
  · rw [e] at eq
    have ey := (ENNReal.add_right_inj ((f j).apply_ne_top x)).mp eq
    apply (ne (PMF.ext ?_)).elim
    intro z
    by_cases hx : z = x
    · exact hx.symm ▸ e
    by_cases hy : z = y
    · exact hy.symm ▸ ey
    exact h z hx hy
  · exact ⟨j,i,gt,flip eq.symm gt,fun z hx hy => (h z hx hy).symm⟩

/-- For a transfer, output laws agree precisely when the two states are merged. -/
private theorem transfer_law (a : Observation.{u,u} S) (hxy : x ≠ y) (lt : p x < q x)
    (h : ∀ z, z ≠ x → z ≠ y → p z = q z) :
    a.law p = a.law q ↔ a.read x = a.read y := by
  let s := (univ.erase y).erase x
  let w (b : a.Output) (z : S) := if b = a.read z then p z else 0
  have splitLaw (r : PMF S) (hr : ∀ z ∈ s, r z = p z) (b : a.Output) :
      a.law r b = (∑ z ∈ s, w b z) +
        ((if b = a.read x then r x else 0) + (if b = a.read y then r y else 0)) := by
    rw [law_apply, tsum_fintype, ← sum_erase_add _ _ (mem_univ y),
      ← sum_erase_add _ _ (show x ∈ univ.erase y by simp [hxy]), add_assoc]
    congr 1
    exact sum_congr rfl fun z hz => by simp only [w, hr z hz]
  have hp := splitLaw p (fun _ _ => rfl)
  have hq := splitLaw q (fun z hz =>
    (h z (mem_erase.mp hz).1 (mem_erase.mp (mem_erase.mp hz).2).1).symm)
  constructor
  · intro e
    by_contra ne
    have eq := congrArg (fun r : PMF a.Output => r (a.read x)) e
    have fin : ∑ z ∈ s, w (a.read x) z ≠ ⊤ := by
      apply ENNReal.sum_ne_top.mpr
      intro z _
      unfold w
      split
      · exact p.apply_ne_top z
      · simp
    exact lt.ne ((ENNReal.add_right_inj fin).mp (by simpa [hp, hq, ne] using eq))
  · intro e
    apply PMF.ext
    intro b
    rw [hp, hq, e]
    by_cases hb : b = a.read y <;> simp [hb, pair_sum hxy h]

/-- Restricting law comparisons to a family preserves every deterministic
accessibility comparison exactly when all two-state transfers are represented. -/
theorem universal_iff {f : I → PMF S} : Universal f ↔ CoversPairs f := by
  refine ⟨Universal.coversPairs, fun hf a b => ⟨fun hab i j =>
    (access_le_iff_laws a b).mp hab _ _, ?_⟩⟩
  intro ht
  apply (access_le_iff a b).mpr
  intro x y e
  by_cases he : x = y
  · rw [he]
  obtain ⟨i,j,lt,_,h⟩ := directed hf he
  exact (transfer_law a he lt h).mp (ht i j ((transfer_law b he lt h).mpr e))

/-- At least one prior per state is necessary for universal equality tests
on a finite system with at least two states, even allowing repeated priors. -/
theorem Universal.card_le [Fintype I] [Nontrivial S] {f : I → PMF S}
    (hf : Universal f) : Fintype.card S ≤ Fintype.card I := by
  let D := Σ y : S, {x : S // x ≠ y}
  have witnesses (d : D) : ∃ ij : I × I,
      f ij.1 d.2.val < f ij.2 d.2.val ∧ f ij.2 d.1 < f ij.1 d.1 ∧
      ∀ z, z ≠ d.2.val → z ≠ d.1 → f ij.1 z = f ij.2 z := by
    obtain ⟨i,j,h⟩ := directed hf.coversPairs d.2.property
    exact ⟨(i,j),h⟩
  let g (d : D) := (witnesses d).choose
  have inj : Function.Injective g := by
    rintro ⟨y, x, hx⟩ ⟨v, u, hu⟩ he
    have h := (witnesses ⟨y,x,hx⟩).choose_spec
    have k := (witnesses ⟨v,u,hu⟩).choose_spec
    unfold g at he
    rw [he] at h
    obtain ⟨a,b,_⟩ := h
    obtain ⟨c,d,e⟩ := k
    have ex : x = u := by
      by_contra hxu
      by_cases hxv : x = v
      · subst x
        exact (not_lt_of_ge d.le) a
      exact a.ne (e x hxu hxv)
    have ey : y = v := by
      by_contra hyv
      exact b.ne (e y (by change y ≠ u; rw [← ex]; exact hx.symm) hyv).symm
    subst x y
    rfl
  have count := Fintype.card_le_of_injective g inj
  have size (y : S) : Fintype.card {x : S // x ≠ y} = Fintype.card S - 1 := by
    rw [Fintype.card_subtype_compl (fun x => x = y), Fintype.card_subtype_eq]
  simp only [D, Fintype.card_sigma, size, sum_const, card_univ, smul_eq_mul,
    Fintype.card_prod] at count
  apply le_of_not_gt
  intro hsmall
  exact (not_lt_of_ge count) (Nat.mul_lt_mul_of_lt_of_le hsmall
    (Nat.le_sub_one_of_lt hsmall) (Nat.sub_pos_of_lt Fintype.one_lt_card))

/-- Give every state one unit of weight and the selected state one extra unit. -/
noncomputable def boosted (x : S) : PMF S :=
  let w := ((Fintype.card S : ℝ≥0∞) + 1)⁻¹
  PMF.ofFintype (fun z => w + if z = x then w else 0) (by
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', if_pos (mem_univ x),
      ← add_one_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

/-- The explicit family has positive mass at every state. -/
theorem boosted_pos (x z : S) : 0 < boosted x z := by
  unfold boosted
  simp only [PMF.ofFintype_apply]
  exact lt_of_lt_of_le (ENNReal.inv_pos.mpr (by simp)) le_self_add

/-- Distinct boosted states yield distinct priors. -/
theorem boosted_injective : Function.Injective (boosted (S := S)) := by
  intro x y e
  by_contra ne
  have he := congrArg (fun p : PMF S => p x) e
  simp only [boosted, PMF.ofFintype_apply, if_pos rfl, if_neg ne, add_zero] at he
  have h := (ENNReal.add_right_inj (ENNReal.inv_ne_top.mpr
    (show (Fintype.card S : ℝ≥0∞) + 1 ≠ 0 by simp))).mp (he.trans (add_zero _).symm)
  simp at h

/-- One full-support prior per state suffices, attaining the lower bound. -/
theorem boosted_universal : Universal (boosted (S := S)) := by
  apply universal_iff.mpr
  intro x y ne
  refine ⟨x,y,boosted_injective.ne ne,?_⟩
  intro z hx hy
  simp only [boosted, PMF.ofFintype_apply, if_neg hx, if_neg hy]

/-- The minimum number of priors with full support is exactly the state count.
Only equality of exact output laws is tested, with a fixed family for all observations. -/
theorem minimum_full_support (S : Type u) [Fintype S] [Nontrivial S] :
    IsLeast {m : ℕ | ∃ f : Fin m → PMF S, Universal f ∧ ∀ i z, 0 < f i z}
      (Fintype.card S) := by
  constructor
  · let e := Fintype.equivFin S
    refine ⟨fun i => boosted (e.symm i), universal_iff.mpr ?_, fun _ _ => boosted_pos _ _⟩
    intro x y ne
    obtain ⟨i,j,h⟩ := boosted_universal.coversPairs x y ne
    exact ⟨e i, e j, by simpa using h⟩
  · rintro m ⟨f,hf,_⟩
    simpa using hf.card_le

end InformationInheritance
