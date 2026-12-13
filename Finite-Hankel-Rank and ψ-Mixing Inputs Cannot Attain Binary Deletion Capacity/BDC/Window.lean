import BDC.RetainedBounds
import BDC.Edits

namespace BDC.Thinning
open BDC.Cylinders BDC.Source BDC.Information
open scoped ENNReal
noncomputable section

theorem as_nonneg {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (x : Word)
    (f : Word → ℝ) (hf : ∀ w, 0 ≤ f w) :
    ENNReal.ofReal (Channel.expect d r x f) =
    Channel.expect (ENNReal.ofReal d) (ENNReal.ofReal r) x (fun y => ENNReal.ofReal (f y)) := by
  induction x generalizing f with
  | nil => rfl
  | cons a x ih =>
    simp only [Channel.expect]
    rw [ENNReal.ofReal_add (mul_nonneg hd (Channel.expect_nonneg ..))
          (mul_nonneg hr (Channel.expect_nonneg ..)), ENNReal.ofReal_mul hd, ENNReal.ofReal_mul hr]
    · rw [ih _ hf, ih _ (fun y => hf (a::y))]
    all_goals first | assumption | exact fun w => hf (a::w)

theorem row_ofReal {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (x y : Word) :
    ENNReal.ofReal (Channel.row d r x y) = Channel.row (ENNReal.ofReal d) (ENNReal.ofReal r) x y := by
  unfold Channel.row
  rw [as_nonneg hd hr _ _ fun w => by split <;> norm_num]
  congr 1
  funext w
  split <;> simp

/-- Finite-window unmarked output law, for an arbitrary (possibly
unnormalized) context cylinder law F. -/
def window (d : E) (n : ℕ) (F : Word → E) (y : Word) : E :=
  exactSum n (fun x => F x * Channel.row d (1-d) x y)

private theorem row_cons_nil (d : E) (b : Bool) (x : Word) :
    Channel.row d (1-d) (b::x) [] = d * Channel.row d (1-d) x [] := by
  simp [Channel.row,Channel.expect,Channel.expect_zero]

private theorem row_cons_cons (d : E) (a b : Bool) (x y : Word) :
    Channel.row d (1-d) (b::x) (a::y) = d * Channel.row d (1-d) x (a::y) +
      (if b=a then (1-d) * Channel.row d (1-d) x y else 0) := by
  by_cases h : b = a <;> simp [Channel.row,Channel.expect,h, Channel.expect_zero]

theorem window_le_read (d : E) (hd : d ≤ 1) (n : ℕ) (F : Word → E)
    (hF : ∀ w, F (w++[false])+F (w++[true])=F w) (y : Word) :
    window d n F y ≤ read d y F := by
  induction n generalizing F y with
  | zero =>
    cases y with
    | nil => simp [window,exactSum,Channel.row,Channel.expect,read]
    | cons a y => simp [window,exactSum,Channel.row,Channel.expect]
  | succ n ih =>
    have child (b : Bool) (w : Word) : F (b::(w++[false])) + F (b::(w++[true])) = F (b::w) := hF (b::w)
    cases y with
    | nil =>
      have e : window d (n+1) F [] = d * window d n (skip 1 F) [] := by
        simp only [window, exactSum, row_cons_nil, skip_one, add_mul, mul_left_comm (F _), exactSum_smul,
          exactSum_add, mul_add]
      rw [e]
      have h := ih (skip 1 F) (skip_consistent F hF) []
      change window d n (skip 1 F) [] ≤ F [false]+F [true] at h
      rw [show F [false]+F [true] = F [] from hF []] at h
      exact (mul_le_mul_right h d).trans (by simpa [read] using mul_le_mul_left hd (F []))
    | cons a y =>
      rw [read_head]
      have e : window d (n+1) F (a::y) =
          (1-d)*window d n (fun t => F (a::t)) y + d*window d n (skip 1 F) (a::y) := by
        cases a <;>
          simp only [window, exactSum, row_cons_cons, skip_one, Bool.false_eq_true, Bool.true_eq_false,
            ↓reduceIte, add_zero, mul_add, add_mul, mul_left_comm (F _), exactSum_add, exactSum_smul] <;> ac_rfl
      rw [e]
      exact add_le_add (mul_le_mul_right (ih _ (child a) y) _) (mul_le_mul_right (ih _ (skip_consistent F hF) _) _)

/-- TIT (3), stationary unphased case. The right side is a cylinder at retained
length |y| and the left side is a probability on variable-length words. -/
theorem outputMass_le_retained {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (P : Family)
    (hP : Stationary P) (n : ℕ) (y : Word) (hdlt : d < 1) :
    outputMass d (1-d) (marginal P n) y ≤ retained d P y := by
  let δ := ENNReal.ofReal d
  have hd : δ < 1 := by simpa [δ] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd0).mpr hdlt
  have e : ENNReal.ofReal (outputMass d (1-d) (marginal P n) y) = window δ n (raw P) y := by
    unfold outputMass window
    rw [exactSum_fin, ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (marginal_nonneg P n x)
      (Channel.row_nonneg d (1-d) hd0 (sub_nonneg.mpr hd1) _ _))]
    apply Finset.sum_congr rfl
    intro x _
    rw [ENNReal.ofReal_mul (marginal_nonneg P n x), row_ofReal hd0 (sub_nonneg.mpr hd1),
      ENNReal.ofReal_sub _ hd0, ENNReal.ofReal_one]
    rfl
  have o : 0 ≤ outputMass d (1-d) (marginal P n) y := Finset.sum_nonneg fun x _ =>
    mul_nonneg (marginal_nonneg P n x) (Channel.row_nonneg d (1-d) hd0 (sub_nonneg.mpr hd1) _ _)
  have f := read_le_empty δ hd (raw P) (raw_right P hP) y
  have bound := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top f)
    (e.le.trans (window_le_read δ hd.le n _ (raw_right P hP) y))
  simpa only [retained,δ,ENNReal.toReal_ofReal o] using bound

end
end BDC.Thinning
