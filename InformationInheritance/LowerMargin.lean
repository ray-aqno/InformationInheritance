import InformationInheritance.Margin

/-! A counting argument using single-state observations against two-state merges. -/
namespace InformationInheritance
open scoped ENNReal Classical
open Finset
universe u v
variable {S : Type u} {I : Type v} [Fintype S] {ε γ : ℝ≥0∞} {f : I → PMF S}

/-- Every ordered state pair admits a transfer of at least the margin in
opposite directions at those coordinates. Other coordinates may also change. -/
theorem Margin.opposite (hm : Margin f γ) (x y : S) (ne : x ≠ y) :
    ∃ i j, f j x + γ ≤ f i x ∧ f i y + γ ≤ f j y := by
  let a : Observation.{u,u} S := ⟨S, fun z => if z = x then x else y⟩
  let b : Observation.{u,u} S := ⟨S, fun z => if z = y then x else z⟩
  have fail : ¬ access a ≤ access b := by
    intro h
    have e := (access_le_iff a b).mp h x y (by simp [b,ne])
    simp [a,ne.symm,ne] at e
  have mass (p : PMF S) : b.law p x = p x + p y := by
    rw [law_apply,tsum_fintype, ← sum_erase_add _ _ (mem_univ y)]
    simp only [b,if_pos rfl]
    congr 1
    calc
      _ = ∑ z ∈ univ.erase y, if x = z then p z else 0 := by
        apply sum_congr rfl
        intro z hz
        simp [(mem_erase.mp hz).1]
      _ = p x := by simp [ne]
    · simp
  have orient (p q : PMF S) (le : q x ≤ p x)
      (gap : γ + tv (b.law p) (b.law q) ≤ tv (a.law p) (a.law q)) :
      q x + γ ≤ p x ∧ p y + γ ≤ q y := by
    have t : γ + tv (b.law p) (b.law q) ≤ p x - q x := by
      apply gap.trans
      have eq : (p x - q x) ⊔ (q x - q x) = p x - q x := by simp
      exact iSup_le fun E => sup_le
        ((indicator_bound x y p q le le_rfl E).trans eq.le)
        ((indicator_bound x y q p le_rfl le E).trans (by simp))
    have h := (add_le_add_left t (q x)).trans (add_tsub_cancel_of_le le).le
    have diff : p x + p y - (q x + q y) ≤ tv (b.law p) (b.law q) := by
      unfold tv
      apply le_iSup_of_le {x}
      apply le_sup_of_le_left
      rw [PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_apply_singleton,mass,mass]
    refine ⟨(add_le_add_left le_self_add _).trans h,?_⟩
    have d := tsub_le_iff_right.mp diff
    apply (ENNReal.add_le_add_iff_left (p.apply_ne_top x)).mp
    calc
      p x + (p y + γ) = p x + p y + γ := (add_assoc ..).symm
      _ ≤ _ := add_le_add_right d γ
      _ = q x + (γ + tv (b.law p) (b.law q)) + q y := by ac_rfl
      _ ≤ _ := add_le_add_right h _
  obtain ⟨i,j,h⟩ := hm a b fail
  rcases le_total (f j x) (f i x) with l|l
  · exact ⟨i,j,orient _ _ l h⟩
  · rw [tv_swap (a.law _),tv_swap (b.law _)] at h
    exact ⟨j,i,orient _ _ l h⟩

/-- Count incidences when a probe serves at most two states and every state
has either an exclusive probe or two distinct probes. -/
private theorem incidence_count [Fintype I] (R : I → S → Prop)
    (cap : ∀ i, #{x | R i x} ≤ 2)
    (enough : ∀ x, ∃ i, R i x ∧ ∀ y, x ≠ y → R i y → ∃ j, j ≠ i ∧ R j x) :
    Fintype.card S ≤ Fintype.card I := by
  let w (i : I) := if #{x | R i x} ≤ 1 then 2 else 1
  let c (i : I) (x : S) := if R i x then w i else 0
  have row (i) : ∑ x, c i x ≤ 2 := by
    unfold c
    rw [← sum_filter, sum_const, smul_eq_mul]
    unfold w
    have := cap i
    split <;> omega
  have col (x) : 2 ≤ ∑ i, c i x := by
    obtain ⟨i,h,more⟩ := enough x
    by_cases lone : #{z | R i z} ≤ 1
    · apply le_trans _ (single_le_sum (f := fun j => c j x) (fun _ _ => Nat.zero_le _) (mem_univ i))
      simp [c,h,w,lone]
    have other : ∃ y, x ≠ y ∧ R i y := by
      by_contra! no
      exact lone (card_le_one.mpr (by
        intro a ha b hb
        have eq (z) (hz : R i z) : x = z := by_contra fun ne => no z ne hz
        exact (eq a (mem_filter.mp ha).2).symm.trans (eq b (mem_filter.mp hb).2)))
    obtain ⟨y,ne,hy⟩ := other
    obtain ⟨j,ji,hj⟩ := more y ne hy
    apply le_trans _ (sum_le_sum_of_subset (f := fun k => c k x) (subset_univ {j,i}))
    rw [sum_pair ji]
    simp only [c,if_pos h,if_pos hj,w]
    split <;> omega
  have t := sum_le_sum (s := univ) (fun x _ => col x)
  rw [sum_comm] at t
  have l := t.trans (sum_le_sum (fun i _ => row i))
  simp only [sum_const,card_univ,smul_eq_mul] at l
  omega

/-- Strictly above one third of the optimal gap, n probes are necessary.
This includes the half-gap boundary and uses no relabeling assumption. -/
theorem Margin.third [Nontrivial S] [Fintype I] (hm : Margin f γ)
    (floor : ∀ i z, ε ≤ f i z) (large : 1 - Fintype.card S * ε < γ + γ + γ) :
    Fintype.card S ≤ Fintype.card I := by
  let d (i : I) (x : S) := f i x - ε
  let R (i : I) (x : S) := γ ≤ d i x ∧ (γ + γ ≤ d i x ∨ ∀ j, ¬ γ + γ ≤ d j x)
  have budget (i) : ∑ x, d i x < γ + γ + γ := by
    unfold d
    rw [excess _ (floor i)]
    exact large
  have single (i x y) (ne : x ≠ y) (hx : γ + γ ≤ d i x) (hy : γ ≤ d i y) : False := by
    apply (not_le_of_gt (budget i))
    apply (add_le_add hx hy).trans
    rw [← sum_pair (f := d i) ne]
    exact sum_le_sum_of_subset (subset_univ _)
  apply incidence_count R
  · intro i
    by_contra! bad
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp bad
    simp only [mem_filter] at hx hy hz
    apply (not_le_of_gt (budget i))
    apply (add_le_add (add_le_add hx.2.1 hy.2.1)
      hz.2.1).trans
    apply le_trans _ (sum_le_sum_of_subset (f := d i) (subset_univ {x,y,z}))
    rw [sum_insert (by simp [xy,xz]),sum_pair yz,add_assoc]
  · intro x
    by_cases big : ∃ i, γ + γ ≤ d i x
    · obtain ⟨i,hi⟩ := big
      exact ⟨i,⟨le_self_add.trans hi,Or.inl hi⟩,fun y ne hy => (single i x y ne hi hy.1).elim⟩
    push_neg at big
    have small (i) : ¬ γ + γ ≤ d i x := not_le_of_gt (big i)
    obtain ⟨i,hi⟩ := hm.heavy floor x
    refine ⟨i,⟨hi,Or.inr small⟩,?_⟩
    intro y ne hy
    have low := hy.2.resolve_left (fun b => single i y x ne.symm b hi)
    obtain ⟨j,k,hj,hk⟩ := hm.opposite x y ne
    refine ⟨j,?_,ENNReal.le_sub_of_add_le_left
      (ne_top_of_le_ne_top ((f j).apply_ne_top x) (floor j x))
      ((add_le_add_right (floor k x) _).trans hj),Or.inr small⟩
    intro eq
    subst j
    apply low k
    apply ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ((f k).apply_ne_top y) (floor k y))
    rw [← add_assoc]
    exact (add_le_add_right ((add_le_add_left hy.1 ε).trans
      (add_tsub_cancel_of_le (floor i y)).le) _).trans hk

/-- Exact minimum throughout the feasible regime strictly above one third
of the maximum separation. The family is fixed before observations are chosen. -/
theorem minimum_margin (S : Type u) [Fintype S] [Nontrivial S]
    (h : Fintype.card S * ε ≤ 1) (feasible : γ ≤ 1 - Fintype.card S * ε)
    (large : 1 - Fintype.card S * ε < γ + γ + γ) :
    IsLeast {m : ℕ | ∃ f : Fin m → PMF S, (∀ i z, ε ≤ f i z) ∧ Margin f γ}
      (Fintype.card S) := by
  constructor
  · let e := Fintype.equivFin S
    refine ⟨fun i => probe h (e.symm i),fun _ _ => probe_floor _ _ _,?_⟩
    intro a b fail
    obtain ⟨x,y,g⟩ := probe_margin h feasible a b fail
    exact ⟨e x,e y,by simpa using g⟩
  · rintro m ⟨f,hf,hm⟩
    simpa using hm.third hf large

end InformationInheritance
