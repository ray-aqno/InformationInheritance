import InformationInheritance.NearOptimal
import InformationInheritance.Boundary

/-! The full radius–margin region, with an explicit design at each point. -/
namespace InformationInheritance.Region
open scoped ENNReal Classical
open Finset
universe u v
variable {S : Type u} [Fintype S] {I : Type v}

/-- A two-state space has no third point outside a distinct pair. -/
theorem two_points (h : Fintype.card S = 2) {x y : S} (ne : x ≠ y) (z : S) :
    z = x ∨ z = y := by
  by_contra! hn
  have lt : 2 < (univ : Finset S).card := two_lt_card.mpr
    ⟨z,mem_univ _,x,mem_univ _,y,mem_univ _,hn.1,hn.2,ne⟩
  simp [h] at lt

/-- The residual budget after paying the uniform lower bound. -/
def budget (S : Type u) [Fintype S] (ε : ℝ) := 1 - Fintype.card S * ε

/-- Conversion between real design parameters and Mathlib probability masses. -/
theorem budget_eq {ε : ℝ} (he : 0 ≤ ε) :
    ENNReal.ofReal (budget S ε) = 1 - Fintype.card S * ENNReal.ofReal ε := by
  rw [budget, ENNReal.ofReal_sub _ (mul_nonneg (by positivity) he), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]

/-- A nonnegative budget makes the floor feasible. -/
theorem feasible {ε : ℝ} (_he : 0 ≤ ε) (ht : 0 ≤ budget S ε) :
    (Fintype.card S : ℝ≥0∞) * ENNReal.ofReal ε ≤ 1 := by
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (sub_nonneg.mp ht)

/-- A family realizes the given radius and largest uniform margin. -/
def Realizes (f : I → PMF S) (ε R M : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ M ∧ (∀ i z, ENNReal.ofReal ε ≤ f i z) ∧
    ∃ h : (Fintype.card S : ℝ≥0∞) * ENNReal.ofReal ε ≤ 1,
      IsLeast {r | ∀ x, ∃ i, tv (f i) (probe h x) ≤ r} (ENNReal.ofReal R) ∧
      IsGreatest {m | Margin f m} (ENNReal.ofReal M)

/-- Numerical region, including saturation. -/
def Inside (S : Type u) [Fintype S] (ε R M : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ M ∧ M ≤ budget S ε - R ∧
    budget S ε - (if Fintype.card S = 2 then (2:ℝ) else 3) * R ≤ M

/-- Two states force the losing reading to be constant, costing only 2R. -/
private theorem binary_bound {f : I → PMF S} {ε R m : ℝ≥0∞}
    (two : Fintype.card S = 2) (h : Fintype.card S * ε ≤ 1)
    (cover : ∀ x, ∃ i, tv (f i) (probe h x) ≤ R) (fin : R ≠ ⊤)
    (le : m + (R + R) ≤ 1 - Fintype.card S * ε) : Margin f m := by
  intro a b bad
  rw [access_le_iff] at bad
  push_neg at bad
  obtain ⟨x,y,e,ne⟩ := bad
  have all (z : S) : b.read z = b.read y := by
    rcases two_points two (show x ≠ y from fun eq => ne (congrArg _ eq)) z with rfl|rfl
    · exact e
    · rfl
  obtain ⟨i,hi⟩ := cover x
  obtain ⟨j,hj⟩ := cover y
  have eq (p : PMF S) : b.law p = PMF.pure (b.read y) := by
    apply PMF.ext
    intro z
    by_cases hz : z = b.read y
    · simp [Observation.law,PMF.map_apply,all,hz,PMF.pure_apply,p.tsum_coe]
    · simp [Observation.law,PMF.map_apply,all,hz,PMF.pure_apply]
  have zero : tv (b.law (f i)) (b.law (f j)) = 0 :=
    (variation.zero_iff _ _).mpr ((eq _).trans (eq _).symm)
  refine ⟨i,j,?_⟩
  rw [zero,add_zero]
  have l := tv_stability a (probe h x) (probe h y) (f i) (f j)
  rw [probe_separation a h ne,tv_swap (probe h x),← add_assoc,
    add_comm (tv (f i) (probe h x)),add_assoc] at l
  exact (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.mpr ⟨fin,fin⟩)).mp
    (le.trans (l.trans (add_le_add_left (add_le_add hi hj) _)))

/-- Every feasible design lies between the two envelopes. -/
theorem necessary [Nontrivial S] {f : I → PMF S} {ε R M : ℝ}
    (he : 0 ≤ ε) (hr : Realizes f ε R M) : Inside S ε R M := by
  obtain ⟨r,m,floor,h,rad,gap⟩ := hr
  have bound := rad.2 (show ∀ x, ∃ i, tv (f i) (probe h x) ≤
    1 - Fintype.card S * ENNReal.ofReal ε - ENNReal.ofReal M from
    fun x => Margin.stable gap.1 floor h x)
  rw [← budget_eq he] at bound
  have cap : ENNReal.ofReal M ≤ ENNReal.ofReal (budget S ε) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty S)
    obtain ⟨i,hi⟩ := Margin.heavy gap.1 floor x
    rw [budget_eq he,← excess _ (floor i)]
    exact hi.trans (single_le_sum (f := fun z => f i z - ENNReal.ofReal ε)
      (fun _ _ => bot_le) (mem_univ x))
  have ht : 0 ≤ budget S ε := by
    apply sub_nonneg.mpr
    rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1),
      ENNReal.ofReal_one,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
    exact h
  have mt := (ENNReal.ofReal_le_ofReal_iff ht).mp cap
  rw [← ENNReal.ofReal_sub _ m,ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr mt)] at bound
  refine ⟨r,m,by linarith,?_⟩
  let c := if Fintype.card S = 2 then (2:ℝ) else 3
  by_cases neg : budget S ε - c * R ≤ 0
  · exact neg.trans m
  apply (ENNReal.ofReal_le_ofReal_iff m).mp
  apply gap.2
  change Margin f (ENNReal.ofReal (budget S ε - c*R))
  by_cases two : Fintype.card S = 2
  · apply binary_bound two h rad.1 ENNReal.ofReal_ne_top
    rw [← budget_eq he,← ENNReal.ofReal_add r r,← ENNReal.ofReal_add
      (le_of_not_ge neg) (add_nonneg r r)]
    apply ENNReal.ofReal_le_ofReal
    simp [c,two]; linarith
  · apply margin_of_cover floor h rad.1
    rw [← budget_eq he,← ENNReal.ofReal_add (le_of_not_ge neg) r,← ENNReal.ofReal_add r r,
      ← ENNReal.ofReal_add (add_nonneg (le_of_not_ge neg) r) (add_nonneg r r)]
    apply ENNReal.ofReal_le_ofReal
    simp [c,two]; linarith

/-- Each row has common mass R−d at y, mass a at its own state, and
mass d at a second state. In the binary case the second state is swapped. -/
structure Design (S : Type u) [Fintype S] where
  ε : ℝ
  R : ℝ
  M : ℝ
  a : ℝ
  d : ℝ
  x : S
  y : S
  z : S
  ne : x ≠ y
  zx : z ≠ x
  binary : z = y ↔ Fintype.card S = 2
  he : 0 ≤ ε
  hm : 0 ≤ M
  hd : 0 ≤ d
  dr : d ≤ R
  total : a + R = budget S ε
  gap : M = a - d - (if Fintype.card S = 2 then 0 else d)

namespace Design
variable (D : Design S)

/-- The movable part is at most the retained diagonal mass. -/
theorem da : D.d ≤ D.a := by
  have eq := D.gap
  split at eq <;> linarith [D.hm,D.hd]

/-- Destination of the secondary mass. -/
noncomputable def dest (i : S) := if i = D.x then D.z else if i = D.y then D.x else i

/-- Real probabilities before conversion to Mathlib PMFs. -/
noncomputable def w (i s : S) : ℝ := D.ε + (if s = D.y then D.R-D.d else 0) +
  (if s = i then D.a else 0) + (if s = D.dest i then D.d else 0)

/-- Every coordinate has at least the specified floor. -/
theorem lower (i s) : D.ε ≤ D.w i s := by
  unfold w
  split_ifs <;> linarith [D.dr,D.hd,D.da]

/-- The common and state-specific components sum to one. -/
noncomputable def row (i : S) : PMF S :=
  PMF.ofFintype (fun s => ENNReal.ofReal (D.w i s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => D.he.trans (D.lower i z)),
      ← ENNReal.ofReal_one]
    congr 1
    simp [w,sum_add_distrib,nsmul_eq_mul]
    have b := D.total
    unfold budget at b
    linarith)

/-- Conversion preserves each real probability. -/
theorem coord (i s) : (D.row i s).toReal = D.w i s :=
  ENNReal.toReal_ofReal (D.he.trans (D.lower i s))

/-- The common background disappears from every signed event comparison. -/
theorem event (i j : S) (E : Set S) :
    contrast (D.row i) (D.row j) E =
    ((if i ∈ E then D.a else 0) + (if D.dest i ∈ E then D.d else 0)) -
    ((if j ∈ E then D.a else 0) + (if D.dest j ∈ E then D.d else 0)) := by
  let atom (x : S) (v : ℝ) (s : S) := if s = x then (if x ∈ E then v else 0) else 0
  have part (s : S) : (if s ∈ E then D.w i s - D.w j s else 0) =
      (atom i D.a s + atom (D.dest i) D.d s) -
      (atom j D.a s + atom (D.dest j) D.d s) := by
    have single (x : S) (v : ℝ) :
        atom x v s = if s ∈ E then (if s = x then v else 0) else 0 := by
      by_cases e : s = x <;> simp [atom,e]
    simp only [single,w]
    by_cases hs : s ∈ E <;> simp [hs]; ring
  simp only [contrast,coord,part,sum_sub_distrib,sum_add_distrib]
  simp [atom]

/-- Every vertex is within R, and the x column forces equality. -/
theorem radius (h : Fintype.card S * ENNReal.ofReal D.ε ≤ 1) :
    IsLeast {r | ∀ x, ∃ i, tv (D.row i) (probe h x) ≤ r} (ENNReal.ofReal D.R) := by
  have dist (i s) : tv (D.row i) (probe h s) =
      ENNReal.ofReal (budget S D.ε - (D.w i s - D.ε)) := by
    rw [vertex_distance h _ (fun z => ENNReal.ofReal_le_ofReal (D.lower i z)),
      ENNReal.ofReal_sub _ (sub_nonneg.mpr (D.lower i s)), budget_eq D.he,
      ENNReal.ofReal_sub _ D.he]
    rfl
  constructor
  · intro s
    refine ⟨s,?_⟩
    rw [dist]
    apply ENNReal.ofReal_le_ofReal
    simp only [w,if_pos rfl]
    split_ifs <;> linarith [D.total,D.dr,D.hd]
  · intro r hr
    obtain ⟨i,hi⟩ := hr D.x
    rw [dist] at hi
    apply le_trans _ hi
    apply ENNReal.ofReal_le_ofReal
    by_cases e : i = D.x
    · simp [w,e,dest,D.ne,D.zx.symm]; linarith [D.total]
    · simp only [w,if_neg D.ne,if_neg (Ne.symm e)]
      split <;> linarith [D.total,D.da,D.hd]

/-- Every cut is witnessed by its two separated rows. The merge loses at
most d, or zero on two states since then the merge is constant. -/
theorem margin : Margin D.row (ENNReal.ofReal D.M) := by
  apply (margin_iff_cuts _ _).mpr
  intro C i j hi hj
  have ne : i ≠ j := fun e => hj (e ▸ hi)
  refine ⟨i,j,?_⟩
  obtain ⟨E,_,eq⟩ := tv_event (D.row i) (D.row j) (merge i j).read
  let F := (merge i j).read ⁻¹' E
  have same : i ∈ F ↔ j ∈ F := by simp [F,merge]
  have cap : contrast (D.row i) (D.row j) F ≤
      if Fintype.card S = 2 then 0 else D.d := by
    rw [event,same]
    by_cases two : Fintype.card S = 2
    · rw [if_pos two]
      have mem (s : S) : s ∈ F ↔ j ∈ F := by
        rcases two_points two ne s with rfl|rfl
        · exact same
        · rfl
      rw [mem (D.dest i),mem (D.dest j),sub_self]
    · rw [if_neg two]; split_ifs <;> linarith [D.hd]
  have low : D.a - D.d ≤ |contrast (D.row i) (D.row j) C| := by
    apply le_trans _ (le_abs_self _)
    rw [event,if_pos hi,if_neg hj]
    split_ifs <;> linarith [D.hd]
  rw [tv_cut _ _ _ ne]
  apply (add_le_add_left (eq.trans_le (ENNReal.ofReal_le_ofReal cap)) _).trans
  rw [← ENNReal.ofReal_add D.hm (by split; exact le_rfl; exact D.hd)]
  exact ENNReal.ofReal_le_ofReal (by linarith [D.gap])

/-- The cut isolating x against the merge of x and y prevents a larger gap. -/
private theorem tight (i j : S) :
    |contrast (D.row i) (D.row j) {D.x}| ≤ D.M +
      |contrast (D.row i) (D.row j) {D.x,D.y}| := by
  let u (s : S) := if s = D.x then D.a else if s = D.y then D.d else 0
  let v (s : S) := if s = D.x then D.a + (if Fintype.card S = 2 then D.d else 0)
    else if s = D.y then D.a + D.d else 0
  have first (s : S) : ((if s ∈ ({D.x} : Set S) then D.a else 0) +
      (if D.dest s ∈ ({D.x} : Set S) then D.d else 0)) = u s := by
    by_cases hx : s = D.x
    · simp [dest,u,hx,D.zx]
    by_cases hy : s = D.y
    · simp [dest,u,hy,D.ne.symm]
    simp [dest,u,hx,hy]
  have second (s : S) : ((if s ∈ ({D.x,D.y} : Set S) then D.a else 0) +
      (if D.dest s ∈ ({D.x,D.y} : Set S) then D.d else 0)) = v s := by
    by_cases hx : s = D.x
    · simp [dest,v,hx,D.zx,D.binary]
    by_cases hy : s = D.y
    · simp [dest,v,hy,D.ne.symm]
    simp [dest,v,hx,hy]
  have both (E : Set S) (g : S → ℝ) (hg : ∀ s, ((if s ∈ E then D.a else 0) +
      (if D.dest s ∈ E then D.d else 0)) = g s) :
      contrast (D.row i) (D.row j) E = g i - g j := by rw [event,hg,hg]
  rw [both _ u first,both {D.x,D.y} v (fun s => by specialize second s; split_ifs at second ⊢ <;> exact second)]
  have point (s : S) : (u s = D.a ∧ v s = D.a + (if Fintype.card S = 2 then D.d else 0)) ∨
      (u s = D.d ∧ v s = D.a + D.d) ∨ (u s = 0 ∧ v s = 0) := by
    unfold u v
    split_ifs <;> simp
  have gap := D.gap
  have pos := D.hm
  have nonneg := D.hd
  rw [abs_le]
  have l := le_abs_self (v i - v j)
  have r := neg_le_abs (v i - v j)
  rcases point i with h|h|h <;> rcases point j with k|k|k <;>
    rw [h.1,k.1] <;> rw [h.2,k.2] at l r ⊢ <;>
    split_ifs at gap l r ⊢ <;> constructor <;> linarith

/-- The prescribed margin is the greatest one achieved by these rows. -/
theorem exact_margin : IsGreatest {m | Margin D.row m} (ENNReal.ofReal D.M) := by
  refine ⟨D.margin,?_⟩
  intro m hm
  obtain ⟨i,j,h⟩ := (margin_iff_cuts _ _).mp hm {D.x} D.x D.y (by simp) (by simp [D.ne.symm])
  rw [tv_cut _ _ _ D.ne] at h
  let p := D.row i
  let q := D.row j
  let E : Set S := {D.x,D.y}
  have b : ENNReal.ofReal |contrast p q E| ≤
      tv ((merge D.x D.y).law p) ((merge D.x D.y).law q) := by
    rcases le_total 0 (contrast p q E) with l|l
    · rw [abs_of_nonneg l]
      exact merge_lower _ _ _ _ _ (by simp [E])
    · rw [abs_of_nonpos l, ← contrast_compl]
      exact merge_lower _ _ _ _ _ (by simp [E])
  apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := |contrast p q E|))).mp
  exact (add_le_add_left b m).trans (h.trans ((ENNReal.ofReal_le_ofReal
    (D.tight i j)).trans ENNReal.ofReal_add_le))

end Design

/-- Reordering or repeating probes changes neither covering radius nor margin. -/
theorem repeat_rows {ε R M : ℝ} {f : S → PMF S} (hf : Realizes f ε R M)
    (g : I → S) (onto : Function.Surjective g) : Realizes (f ∘ g) ε R M := by
  obtain ⟨r,m,hp,h,rad,gap⟩ := hf
  refine ⟨r,m,fun i => hp (g i),h,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro x
    obtain ⟨s,hs⟩ := rad.1 x
    obtain ⟨i,rfl⟩ := onto s
    exact ⟨i,hs⟩
  · intro b hb
    apply rad.2
    intro x
    obtain ⟨i,hi⟩ := hb x
    exact ⟨g i,hi⟩
  · intro a b fail
    obtain ⟨s,t,ht⟩ := gap.1 a b fail
    obtain ⟨i,rfl⟩ := onto s
    obtain ⟨j,rfl⟩ := onto t
    exact ⟨i,j,ht⟩
  · intro k hk
    apply gap.2
    intro a b fail
    obtain ⟨i,j,hij⟩ := hk a b fail
    exact ⟨g i,g j,hij⟩

/-- Select two distinct states and a third when available. -/
private theorem anchors (S : Type u) [Fintype S] [Nontrivial S] :
    ∃ x y z : S, x ≠ y ∧ z ≠ x ∧ (z = y ↔ Fintype.card S = 2) := by
  by_cases h : Fintype.card S = 2
  · obtain ⟨x,y,ne⟩ := exists_pair_ne S
    exact ⟨x,y,y,ne,ne.symm,by simp [h]⟩
  have lt : 2 < (univ : Finset S).card := by
    rw [card_univ]
    have := Fintype.one_lt_card (α := S)
    omega
  obtain ⟨x,_,y,_,z,_,xy,xz,yz⟩ := two_lt_card.mp lt
  exact ⟨x,y,z,xy,xz.symm,by simp [h,yz.symm]⟩

/-- Every point between the envelopes is attained directly. Choose d = a−M
for two states and d = (a−M)/2 otherwise, where a = t−R. -/
theorem sufficient [Nontrivial S] {ε R M : ℝ} (he : 0 ≤ ε) (inside : Inside S ε R M) :
    ∃ f : S → PMF S, Realizes f ε R M := by
  obtain ⟨r,m,upper,lower⟩ := inside
  obtain ⟨x,y,z,ne,zx,binary⟩ := anchors S
  let a := budget S ε - R
  let d := if Fintype.card S = 2 then a - M else (a - M)/2
  let D : Design S := {
    ε := ε, R := R, M := M, a := a, d := d, x := x, y := y, z := z
    ne := ne, zx := zx, binary := binary, he := he, hm := m
    hd := by unfold d a; split <;> linarith
    dr := by unfold d a; split_ifs at lower ⊢ <;> linarith
    total := sub_add_cancel _ _
    gap := by unfold d; split_ifs <;> ring }
  have h := feasible (S := S) he (by linarith)
  exact ⟨D.row,r,m,fun i s => ENNReal.ofReal_le_ofReal (D.lower i s),h,
    D.radius h,D.exact_margin⟩

/-- Complete attainable region for any finite nontrivial state space and
at least as many probes as states. Repeated priors are allowed. -/
theorem attainable_iff (S : Type u) (I : Type v) [Fintype S] [Nontrivial S] [Fintype I]
    (size : Fintype.card S ≤ Fintype.card I) {ε R M : ℝ} (he : 0 ≤ ε) :
    (∃ f : I → PMF S, Realizes f ε R M) ↔ Inside S ε R M := by
  constructor
  · rintro ⟨f,hf⟩
    exact necessary he hf
  · intro h
    obtain ⟨f,hf⟩ := sufficient he h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
    exact ⟨_,repeat_rows hf _ (Function.invFun_surjective e.injective)⟩

end InformationInheritance.Region
