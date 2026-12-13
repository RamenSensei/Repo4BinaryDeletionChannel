import BDC.Contrast
import BDC.Capacity

/-! Edits on positive-mass raw words, allowing arbitrary forbidden source
words. Law extension back to the full binary input alphabet preserves both
the KL charge and the unmarked information bound. -/
namespace BDC.SupportEdit
open BDC.Channel BDC.Information BDC.Source BDC.Rate BDC.EditCost BDC.Thinning
open BDC.Cylinders (Stationary Family mass)
open scoped BigOperators
noncomputable section

def support (P : Family) (n : ℕ) : Finset (Raw n) := Finset.univ.filter (fun x => 0 < marginal P n x)

abbrev Atom (P : Family) (n : ℕ) := ↥(support P n)
def ref (P : Family) (n : ℕ) (x : Atom P n) := marginal P n x.val

theorem ref_pos {P : Family} {n : ℕ} (x : Atom P n) : 0 < ref P n x := (Finset.mem_filter.mp x.property).2

def extend {P : Family} {n : ℕ} (p : Atom P n → ℝ) (x : Raw n) :=
  if h : x ∈ support P n then p ⟨x,h⟩ else 0

theorem sum_extend {P : Family} {n : ℕ} (p : Atom P n → ℝ) :
    ∑ x, extend p x = ∑ x, p x := by
  classical
  calc
    _ = ∑ x ∈ support P n, extend p x := by
      apply Eq.symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => dif_neg hx)
    _ = _ := by
      rw [← Finset.sum_coe_sort (support P n) _]
      apply Finset.sum_congr rfl
      intro x _
      exact dif_pos x.property

theorem extend_ref (P : Family) (n : ℕ) : extend (ref P n) = marginal P n := by
  funext x
  by_cases hx : x ∈ support P n
  · exact dif_pos hx
  · have hno : ¬ 0 < marginal P n x := by simpa [support] using hx
    rw [extend,dif_neg hx]
    exact le_antisymm (marginal_nonneg P n x) (le_of_not_gt hno)

theorem ref_total {P : Family} (hP : Stationary P) (n : ℕ) : ∑ x, ref P n x = 1 := by
  rw [←sum_extend,extend_ref,marginal_total P hP n]

theorem sum_ref_stat (P : Family) (n : ℕ) (f : Raw n → ℝ) :
    ∑ x : Atom P n, ref P n x * f x.val = ∑ x : Raw n, marginal P n x * f x := by
  rw [←sum_extend (fun x : Atom P n => ref P n x * f x.val)]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ support P n
  · simp [extend,hx,ref]
  · have hno : marginal P n x=0 := by
      have hh := congrFun (extend_ref P n) x
      simpa only [extend,dif_neg hx] using hh.symm
    simp [extend,hno,hx]

theorem weighted_extend {P : Family} {n : ℕ} (p : Atom P n → ℝ) (f : Raw n → ℝ) :
    ∑ x, extend p x * f x = ∑ x : Atom P n, p x * f x.val := by
  rw [←sum_extend (fun x : Atom P n => p x * f x.val)]
  exact Finset.sum_congr rfl (fun x _ => by by_cases hx : x ∈ support P n <;> simp [extend,hx])

theorem kl_extend {P : Family} {n : ℕ} (p : Atom P n → ℝ) :
    kl (extend p) (marginal P n) = kl p (ref P n) := by
  unfold kl
  rw [weighted_extend]
  apply Finset.sum_congr rfl
  intro x _
  simp [extend,x.property,ref]

private theorem fiber_pos {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]
    {q : X → ℝ} (hq : ∀ x, 0 < q x) {θ U l ε : ℝ} (hl : 0 < l)
    {c : Cell X E} (comp : Compared q θ U l ε c) (x : X) :
    0 < fiberMass q c.target c.exterior (c.exterior x) :=
  (mul_pos (mul_pos hl comp.target_pos) (total_fiber_pos q hq c.exterior x)).trans_le (comp.lower _)

theorem markov {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]
    {q : X → ℝ} (hq : ∀ x, 0 < q x) {θ U l ε : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hl : 0 < l) {c : Cell X E} (hc : Compared q θ U l ε c) (x : X) :
    (∀ y, 0 ≤ editKernel c.source θ (buffers q c.target c.exterior) x y) ∧
    ∑ y, editKernel c.source θ (buffers q c.target c.exterior) x y = 1 := by
  refine ⟨edit_nonneg _ hθ hθ1 _ (buffers_nonneg q hq _ _) x, ?_⟩
  apply edit_normalized
  intro t _
  rw [← buffers_one q c.target c.exterior t (fiber_pos hq hl hc t)]
  apply Eq.symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz
  simp [buffers,hz]

theorem sweep_law {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]
    {q : X → ℝ} (hq : ∀ x, 0 < q x) {θ U l ε : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hl : 0 < l) (cells : List (Cell X E)) (comp : ∀ c ∈ cells, Compared q θ U l ε c)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x,p x=1) :
    (∀ x, 0 ≤ sweep q θ cells p x) ∧ ∑ x, sweep q θ cells p x = 1 := by
  induction cells generalizing p with
  | nil => exact ⟨hp,h1⟩
  | cons c cs ih =>
    let T := editKernel c.source θ (buffers q c.target c.exterior)
    have hT := markov hq hθ hθ1 hl (comp c (by simp))
    apply ih (fun c' hc' => comp c' (List.mem_cons_of_mem _ hc')) (push p T)
    · exact fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hp x) ((hT x).1 y)
    · unfold push
      rw [Finset.sum_comm]
      have total (x : X) : ∑ i, T x i = 1 := (hT x).2
      simpa only [←Finset.mul_sum, total, mul_one] using h1

/-- Finite-block VI.C bound for a genuine sequential buffered edit. It uses
the original source's retained reference and treats zero raw atoms by restriction. -/
theorem swept_information {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (P : Family) (hP : Stationary P)
    (g : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (bounds : ProductBounds P g c C)
    (letters : ∀ b : Bool, 0 < mass P [b])
    {E : Type*} [DecidableEq E] (n : ℕ) (cells : List (Cell (Atom P n) E))
    {θ U l ε : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hU : 0 ≤ U) (hl : 0 < l)
    (sep : cells.Pairwise separate) (comp : ∀ c ∈ cells, Compared (ref P n) θ U l ε c) :
    let q := ref P n
    let p := sweep q θ cells q
    (∑ x : Atom P n, p x * rowScore d (1-d) (retained d P) (List.ofFn x.val)) -
      editBudget q θ U l ε cells / Real.log 2 ≤ blockCapacity d n := by
  let q := ref P n
  let p := sweep q θ cells q
  have law := sweep_law (fun x : Atom P n => ref_pos x) hθ hθ1 hl cells comp q
    (fun x => (ref_pos x).le) (ref_total hP n)
  have he (x : Raw n) : 0 ≤ extend p x := by
    unfold extend
    split <;> first | exact law.1 _ | rfl
  have h1 : ∑ x, extend p x = 1 := (sum_extend p).trans law.2
  have ha (x : Raw n) (hp : 0 < extend p x) : 0 < marginal P n x := by
    unfold extend at hp
    split at hp
    next hx => exact (Finset.mem_filter.mp hx).2
    next => exact False.elim (lt_irrefl _ hp)
  have h := BDC.ScoreGain.stationary_edited_info_lower hd hd1 P hP g hc hC bounds letters
    (extend p) he h1 ha
  have hkl := sequential_edit_cost q (fun x => ref_pos x) hθ hθ1 hU hl cells sep comp
  rw [weighted_extend,kl_extend] at h
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (sub_le_sub_left (div_le_div_of_nonneg_right hkl hl2.le) _).trans
    (h.trans (le_blockCapacity d n ⟨_,he,h1⟩))

end
end BDC.SupportEdit
