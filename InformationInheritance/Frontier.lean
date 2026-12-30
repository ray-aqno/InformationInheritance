import InformationInheritance.Boundary

/-! The frontier of strict witness systems. Feasibility of a common strict
witness pattern matters when replacing strict inequalities by weak ones. -/
namespace InformationInheritance
open scoped Topology Classical
open Filter
universe u v w
variable {X : Type u} [TopologicalSpace X] {K : Type v} {J : Type w}
variable (L : K → J → X → ℝ)

/-- A pattern selects one witness per test. Each witness imposes finitely
many strict inequalities. -/
def cell (k : K) : Set X := {x | ∀ j, 0 < L k j x}

/-- For continuous scores admitting interpolation, a point lies on the
frontier iff it fails every strict pattern but weakly satisfies a pattern
which is strictly feasible somewhere in the same domain. -/
theorem frontier_cells [Finite K] [Finite J]
    (cont : ∀ k j, Continuous (L k j))
    (mix : ∀ x y : X, ∃ p : ℝ → X, Tendsto p (𝓝[>] 0) (𝓝 x) ∧
      ∀ t : ℝ, 0 < t → t < 1 → ∀ k j,
      L k j (p t) = (1-t) * L k j x + t * L k j y) (x : X) :
    x ∈ frontier (⋃ k, cell L k) ↔
      (∀ k, ¬ ∀ j, 0 < L k j x) ∧
      ∃ k, (∃ y, ∀ j, 0 < L k j y) ∧ ∀ j, 0 ≤ L k j x := by
  have op : IsOpen (⋃ k, cell L k) := by
    apply isOpen_iUnion
    intro k
    have e : cell L k = ⋂ j, {z | 0 < L k j z} := by ext; simp [cell]
    rw [e]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (cont k j)
  rw [op.frontier_eq,closure_iUnion_of_finite,Set.mem_diff,Set.mem_iUnion,Set.mem_iUnion,
    not_exists,and_comm]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨y,_,hy⟩ := mem_closure_iff.mp hk Set.univ isOpen_univ (Set.mem_univ _)
    refine ⟨k,⟨y,hy⟩,fun j => ?_⟩
    exact closure_minimal (fun z hz => (hz j).le) (isClosed_le continuous_const (cont k j)) hk
  · rintro ⟨k,⟨y,hy⟩,hx⟩
    obtain ⟨p,hp,he⟩ := mix x y
    refine ⟨k,mem_closure_of_tendsto hp ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
    intro j
    rw [he t ht ht']
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (le_of_lt ht')) (hx j))
      (mul_pos ht (hy j))

variable {S : Type u} {I : Type v} [Fintype S]

/-- A critical comparison consists of a cut and two states on opposite sides. -/
abbrev Challenge (S : Type u) := {c : Set S × S × S // c.2.1 ∈ c.1 ∧ c.2.2 ∉ c.1}

/-- Each constraint compares a cut to an event compatible with its merge. -/
abbrev Constraint (S : Type u) :=
  Σ c : Challenge S, {E : Set S // c.val.2.1 ∈ E ↔ c.val.2.2 ∈ E}

/-- Signed advantage for one orientation of the two chosen probes. -/
noncomputable def advantage (k : Challenge S → I × I) (j : Constraint S)
    (f : I → PMF S) : ℝ :=
  let p := f (k j.1).1
  let q := f (k j.1).2
  contrast p q j.1.val.1 - contrast p q j.2.val

/-- Completeness is a finite union of strict linear systems for finite probe families. -/
theorem tests_iff_pattern (f : I → PMF S) :
    Tests variation f ↔ ∃ k, ∀ j, 0 < advantage k j f := by
  rw [tests_iff_contrasts]
  constructor
  · intro h
    have orient (c : Challenge S) : ∃ ij : I × I, ∀ E : Set S,
        (c.val.2.1 ∈ E ↔ c.val.2.2 ∈ E) →
        contrast (f ij.1) (f ij.2) E < contrast (f ij.1) (f ij.2) c.val.1 := by
      obtain ⟨i,j,hij⟩ := h _ _ _ c.property.1 c.property.2
      rcases le_total 0 (contrast (f i) (f j) c.val.1) with pos|neg
      · exact ⟨(i,j),fun E he => (hij E he).trans_eq (abs_of_nonneg pos)⟩
      have swap (A : Set S) : contrast (f j) (f i) A = -contrast (f i) (f j) A := by
        unfold contrast
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro z _
        split <;> simp
      refine ⟨(j,i),fun E he => ?_⟩
      have b := hij Eᶜ (not_congr he)
      rw [contrast_compl,abs_of_nonpos neg] at b
      exact (swap E).trans_lt (b.trans_eq (swap _).symm)
    choose k hk using orient
    exact ⟨k,fun j => sub_pos.mpr (hk j.1 _ j.2.property)⟩
  · rintro ⟨k,h⟩ C x y hx hy
    let c : Challenge S := ⟨(C,x,y),hx,hy⟩
    exact ⟨(k c).1,(k c).2,fun E he =>
      (sub_pos.mp (h ⟨c,E,he⟩)).trans_le (le_abs_self _)⟩

/-- Exact relative frontier for a continuous parametrization of probe families
allowing straight-line interpolation of the advantages. -/
theorem probe_frontier [Fintype I] (P : X → I → PMF S)
    (cont : ∀ k j, Continuous (fun x => advantage k j (P x)))
    (mix : ∀ x y : X, ∃ p : ℝ → X, Tendsto p (𝓝[>] 0) (𝓝 x) ∧
      ∀ t : ℝ, 0 < t → t < 1 → ∀ k j,
      advantage k j (P (p t)) = (1-t)*advantage k j (P x) + t*advantage k j (P y))
    (x : X) :
    x ∈ frontier {z | Tests variation (P z)} ↔ ¬ Tests variation (P x) ∧
      ∃ k, (∃ y, ∀ j, 0 < advantage k j (P y)) ∧ ∀ j, 0 ≤ advantage k j (P x) := by
  let A := fun k j z => advantage k j (P z)
  have eq : {z | Tests variation (P z)} = ⋃ k, cell A k := by
    ext z
    simp only [Set.mem_setOf_eq,tests_iff_pattern,Set.mem_iUnion,cell,A]
  rw [eq,frontier_cells A cont mix,tests_iff_pattern,not_exists]
end InformationInheritance
