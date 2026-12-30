import InformationInheritance.Margin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith

/-! Total variation tests must distinguish every direction in the space of priors. -/
namespace InformationInheritance
open scoped ENNReal Classical
open Finset
universe u v
variable {S : Type u} {I : Type v} [Fintype S]

/-- Expectations of a real observable under the entire family. -/
noncomputable def expectations (f : I → PMF S) : (S → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun g i := ∑ z, (f i z).toReal * g z
  map_add' := by intros; ext; simp [mul_add,sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_sum, mul_left_comm]

/-- Expected values of a function in [0,1] differ by at most the
total variation seen after merging two states where the function vanishes. -/
private theorem weighted_bound (p q : PMF S) (x y : S) (g : S → ℝ)
    (hx : g x = 0) (hy : g y = 0) (lo : ∀ z, 0 ≤ g z) (hi : ∀ z, g z ≤ 1) :
    let b : Observation.{u,u} S := ⟨S,fun z => if z = x then y else z⟩
    ENNReal.ofReal (∑ z, ((p z).toReal - (q z).toReal) * g z) ≤ tv (b.law p) (b.law q) := by
  let E : Set S := {z | z ≠ y ∧ (q z).toReal ≤ (p z).toReal}
  let r (z : S) := if z = x then y else z
  let w (m : PMF S) := (r ⁻¹' E).indicator (⇑m)
  have fin (m : PMF S) (z : S) : w m z ≠ ⊤ :=
    ne_top_of_le_ne_top (m.apply_ne_top z) (Set.indicator_le_self _ _ _)
  have pt (z : S) : ((p z).toReal - (q z).toReal) * g z ≤
      (w p z).toReal - (w q z).toReal := by
    by_cases hz : z = x
    · simp [w,E,r,hz,hx]
    by_cases zy : z = y
    · simp [w,E,r,hz,zy,hy]
    by_cases e : (q z).toReal ≤ (p z).toReal
    · simpa [w,Set.indicator,E,r,hz,zy,e] using
        mul_le_of_le_one_right (sub_nonneg.mpr e) (hi z)
    · simpa [w,Set.indicator,E,r,hz,zy,e] using
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge e)) (lo z)
  change _ ≤ tv (p.map r) (q.map r)
  unfold tv
  apply le_iSup_of_le E
  apply le_sup_of_le_left
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_apply,
    PMF.toOuterMeasure_apply,tsum_fintype,tsum_fintype]
  have h := sum_le_sum (s := univ) (fun z _ => pt z)
  rw [sum_sub_distrib, ← ENNReal.toReal_sum (fun z _ => fin p z),
    ← ENNReal.toReal_sum (fun z _ => fin q z)] at h
  apply (ENNReal.ofReal_le_ofReal h).trans
  rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr (fun z _ => fin p z)),
    ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr (fun z _ => fin q z))]

/-- A function with the same expectation under every probe must be constant.
Otherwise the maximum indicator appears dominated by the merge of the extrema. -/
theorem Tests.constant {f : I → PMF S} (ht : Tests variation f) (v : S → ℝ)
    (same : ∀ i j, expectations f v i = expectations f v j) (s t : S) : v s = v t := by
  letI : Nonempty S := ⟨s⟩
  obtain ⟨x,_,mx⟩ := exists_max_image univ v univ_nonempty
  obtain ⟨y,_,mn⟩ := exists_min_image univ v univ_nonempty
  have high (z) := mx z (mem_univ z)
  have low (z) := mn z (mem_univ z)
  by_cases le : v x ≤ v y
  · exact le_antisymm ((high s).trans (le.trans (low t))) ((high t).trans (le.trans (low s)))
  have pos := sub_pos.mpr (lt_of_not_ge le)
  have ne : x ≠ y := fun h => le (by rw [h])
  let g (z : S) := (v z - v y) / (v x - v y) - if z = x then 1 else 0
  have gx : g x = 0 := by simp [g,div_self pos.ne']
  have gy : g y = 0 := by simp [g,ne.symm]
  have lo (z) : 0 ≤ g z := by
    by_cases e : z = x
    · rw [e,gx]
    simpa [g,e] using div_nonneg (sub_nonneg.mpr (low z)) pos.le
  have hi (z) : g z ≤ 1 := by
    refine (sub_le_self _ (by split <;> norm_num : (0:ℝ) ≤ if z = x then 1 else 0)).trans ?_
    exact (div_le_one pos).mpr (by linarith [high z])
  let a : Observation.{u,u} S := ⟨S,fun z => if z = x then x else y⟩
  let b : Observation.{u,u} S := ⟨S,fun z => if z = x then y else z⟩
  have moment (i : I) : ∑ z, (f i z).toReal * g z =
      (expectations f v i - v y) / (v x - v y) - (f i x).toReal := by
    have total : ∑ z, (f i z).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun z _ => (f i).apply_ne_top z), ← tsum_fintype,
        PMF.tsum_coe,ENNReal.toReal_one]
    simp only [g,mul_sub,mul_div_assoc',mul_ite,mul_one,mul_zero,sum_sub_distrib,
      div_eq_mul_inv,← mul_assoc,← sum_mul,total,one_mul,sum_ite_eq',mem_univ,if_true]
    rfl
  have diff (i j) : f i x - f j x ≤ tv (b.law (f i)) (b.law (f j)) := by
    have h := weighted_bound (f j) (f i) x y g gx gy lo hi
    dsimp only at h
    simp only [sub_mul,sum_sub_distrib,moment,same j i,sub_sub_sub_cancel_left] at h
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ((f i).apply_ne_top x),
      ENNReal.ofReal_toReal ((f j).apply_ne_top x),tv_swap] at h
    exact h
  have hab : access a ≤ access b := by
    apply (ht a b).mpr
    intro i j
    have bound (k l : I) (e : f k x ≤ f l x) :
        tv (a.law (f k)) (a.law (f l)) ≤ tv (b.law (f k)) (b.law (f l)) := by
      apply le_trans _ (diff l k |>.trans_eq (tv_swap _ _))
      exact iSup_le fun E => sup_le
        ((indicator_bound x y _ _ le_rfl e E).trans (by simp))
        ((indicator_bound x y _ _ e le_rfl E).trans (by simp))
    rcases le_total (f i x) (f j x) with e|e
    · exact bound i j e
    · simpa only [tv_swap (a.law (f j)), tv_swap (b.law (f j))] using bound j i e
  have bad := (access_le_iff a b).mp hab x y (by simp [b,ne.symm])
  simp [a,ne,ne.symm] at bad

/-- Universal TV tests have full column rank. Zero expectation at every
probe forces a constant observable, whose constant must itself be zero. -/
theorem Tests.full_rank [Nontrivial S] {f : I → PMF S} (ht : Tests variation f) :
    Function.Injective (expectations f) := by
  obtain ⟨i,x,_,_⟩ := ht.nonuniform variation
  intro v w hv
  have h : expectations f (v - w) = 0 := by rw [map_sub,hv,sub_self]
  have c := ht.constant (v - w) (by intros; rw [h]; rfl)
  have total : ∑ z, (f i z).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun z _ => (f i).apply_ne_top z), ← tsum_fintype,
      PMF.tsum_coe,ENNReal.toReal_one]
  have z : (v - w) x = 0 := by
    have eq : ∑ s, (f i s).toReal * (v - w) s = 0 := congrFun h i
    simpa only [fun s => c s x, ← sum_mul,total,one_mul] using eq
  exact sub_eq_zero.mp (funext fun s => (c s x).trans z)

/-- Any finite family detecting every failed comparison by TV has at least
as many members as states, regardless of symmetry, support or margin. -/
theorem Tests.tv_card_le [Nontrivial S] [Fintype I] {f : I → PMF S}
    (ht : Tests variation f) : Fintype.card S ≤ Fintype.card I := by
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective ht.full_rank

/-- Exact minimum for every positive feasible gap, including arbitrarily
small gaps. A floor of zero permits arbitrary priors. -/
theorem minimum_positive_margin (S : Type u) [Fintype S] [Nontrivial S] {ε γ : ℝ≥0∞}
    (h : Fintype.card S * ε ≤ 1) (pos : 0 < γ) (feasible : γ ≤ 1 - Fintype.card S * ε) :
    IsLeast {m : ℕ | ∃ f : Fin m → PMF S, (∀ i z, ε ≤ f i z) ∧ Margin f γ}
      (Fintype.card S) := by
  constructor
  · let e := Fintype.equivFin S
    refine ⟨fun i => probe h (e.symm i),fun _ _ => probe_floor _ _ _,?_⟩
    intro a b fail
    obtain ⟨x,y,g⟩ := probe_margin h feasible a b fail
    exact ⟨e x,e y,by simpa using g⟩
  · rintro m ⟨f,_,hm⟩
    simpa using (hm.tests pos).tv_card_le

end InformationInheritance
