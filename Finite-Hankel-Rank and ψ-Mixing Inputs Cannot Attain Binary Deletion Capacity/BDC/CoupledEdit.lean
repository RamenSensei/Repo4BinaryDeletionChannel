import BDC.SupportEdit

/-! A path coupling for the actual sequential buffered sweep. The charged
functions may depend on the *original* word, including its whole deletion
row. The fresh propensity is paid only when the original core is eligible. -/
namespace BDC.CoupledEdit
open BDC.EditCost BDC.SupportEdit
open scoped BigOperators
noncomputable section
variable {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]

/-- Every path records exactly the cells whose fresh coin invokes buffered
resampling, in their original order. -/
inductive Path : List (Cell X E) → X → X → List (Cell X E) → Prop
  | nil (x : X) : Path [] x x []
  | skip {c cs x z edited} : Path cs x z edited → Path (c::cs) x z edited
  | move {c : Cell X E} {cs x y z edited} : x ∈ c.source → y ∈ c.target →
      c.exterior x = c.exterior y → Path cs y z edited → Path (c::cs) x z (c::edited)

def back (q : X → ℝ) (θ : ℝ) : List (Cell X E) → (X → ℝ) → X → ℝ
  | [], f => f
  | c::cs, f => fun x => ∑ y, editKernel c.source θ (buffers q c.target c.exterior) x y * back q θ cs f y

theorem duality (q : X → ℝ) (θ : ℝ) (cs : List (Cell X E)) (p f : X → ℝ) :
    ∑ y, sweep q θ cs p y * f y = ∑ x, p x * back q θ cs f x := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih =>
    rw [sweep,ih]
    simp only [push,Finset.sum_mul,back,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm

def charge (w : Cell X E → ℝ) (x : X) (cs : List (Cell X E)) :=
  (cs.map (fun c => if x ∈ c.source then w c else 0)).sum

private theorem back_step (q : X → ℝ) (θ : ℝ) (c : Cell X E) (cs : List (Cell X E)) (f : X → ℝ) (x : X) :
    back q θ (c::cs) f x = stay c.source θ x * back q θ cs f x +
      (if x ∈ c.source then θ * ∑ y, buffers q c.target c.exterior x y * back q θ cs f y else 0) := by
  simp only [back,editKernel,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.sum_ite_irrel,Finset.sum_const_zero,mul_assoc,Finset.mul_sum]

private theorem back_lower (q : X → ℝ) (hq : ∀ x, 0 < q x)
    {θ U l ε : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hl : 0 < l)
    (w : Cell X E → ℝ) (f : X → ℝ) (cs : List (Cell X E))
    (sep : cs.Pairwise separate) (comp : ∀ c ∈ cs, Compared q θ U l ε c)
    (x : X) (A : ℝ)
    (bound : ∀ z moved, Path cs x z moved → A + (moved.map w).sum ≤ f z) :
    A + θ*charge w x cs ≤ back q θ cs f x := by
  induction cs generalizing x A with
  | nil => simpa [back,charge] using bound x [] (.nil x)
  | cons c cs ih =>
    obtain ⟨sf,st⟩ := List.pairwise_cons.mp sep
    have hc := comp c (by simp)
    have ct := fun c' hc' => comp c' (List.mem_cons_of_mem _ hc')
    have skip := ih st ct x A (fun z moved h => bound z moved (.skip h))
    rw [back_step]
    by_cases hx : x ∈ c.source
    · simp only [stay,hx,ite_true]
      have hbf := buffers_nonneg q hq c.target c.exterior
      have total : ∑ y, buffers q c.target c.exterior x y = 1 := by
        have hpos := (mul_pos (mul_pos hl hc.target_pos) (total_fiber_pos q hq c.exterior x)).trans_le (hc.lower _)
        rw [← buffers_one q c.target c.exterior x hpos]
        exact (Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => by simp [buffers,hy])).symm
      have moveavg : A+w c+θ*charge w x cs ≤ ∑ y, buffers q c.target c.exterior x y * back q θ cs f y := by
        calc
          _ = ∑ y, buffers q c.target c.exterior x y * (A+w c+θ*charge w x cs) := by
              rw [←Finset.sum_mul,total,one_mul]
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro y _
            by_cases hz : buffers q c.target c.exterior x y = 0
            · simp [hz]
            · have hy : y ∈ c.target ∧ c.exterior x = c.exterior y := by
                by_contra hn
                exact hz (by simp [buffers,hn])
              have ch : charge w y cs = charge w x cs := by
                apply congrArg List.sum
                apply List.map_congr_left
                intro a ha
                simp only [(sf a ha x y hy.2).1.symm]
              apply mul_le_mul_of_nonneg_left _ (hbf x y)
              rw [←ch]
              apply ih st ct y (A+w c)
              intro z moved h
              simpa [add_assoc] using bound z (c::moved) (.move hx hy.1 hy.2 h)
      have s := mul_le_mul_of_nonneg_left skip (sub_nonneg.mpr hθ1.le)
      have m := mul_le_mul_of_nonneg_left moveavg hθ
      simp only [charge,List.map_cons,List.sum_cons,hx,ite_true] at *
      linarith only [s,m]
    · simpa [stay,hx,charge] using skip

/-- Expected score improvement under an old-word pathwise bound. This is a
finite coupling calculation, allowing the entire original raw deletion row
to enter the cut charge, with no change-of-measure for the original costs. -/
theorem old_word_gain (q : X → ℝ) (hq : ∀ x, 0 < q x)
    {θ U l ε : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hl : 0 < l)
    (w : Cell X E → X → ℝ) (f : X → ℝ) (cs : List (Cell X E))
    (sep : cs.Pairwise separate) (comp : ∀ c ∈ cs, Compared q θ U l ε c)
    (bound : ∀ x z moved, Path cs x z moved → f x + (moved.map (w · x)).sum ≤ f z) :
    (∑ x, q x*f x) + θ*(cs.map (fun c => ∑ x ∈ c.source, q x*w c x)).sum ≤
      ∑ z, sweep q θ cs q z * f z := by
  rw [duality]
  have sumcharge (t : List (Cell X E)) :
      ∑ x, q x * charge (w · x) x t = (t.map (fun c => ∑ x ∈ c.source, q x * w c x)).sum := by
    induction t with
    | nil => simp [charge]
    | cons c t ih =>
      simp only [charge,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,
        ←Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact congrArg (_+·) ih
  rw [←sumcharge,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [show q x * f x + θ * (q x * charge (w · x) x cs) = q x*(f x+θ*charge (w · x) x cs) by ring]
  exact mul_le_mul_of_nonneg_left (back_lower q hq hθ hθ1 hl (w · x) f cs sep comp x (f x) (bound x)) (hq x).le

end
end BDC.CoupledEdit
