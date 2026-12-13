import BDC.PhaseChunk

namespace BDC.PhaseChunk
open BDC.Cylinders BDC.Source BDC.Rate BDC.Information BDC.Chunk BDC.BlockVariance BDC.CyclicGeometry Finset
noncomputable section

private theorem two_step (s : ℕ→ℝ) (q : ℝ) (q0 : 0<q) (q1 : q<1) (step : ∀ m,s (m+2) ≤ s m*q) :
    ∃ B ρ : ℝ, 0<B ∧ 0<ρ ∧ ρ<1 ∧ ∀ m,s m ≤ B*ρ^m := by
  let ρ := Real.sqrt q
  have sq : ρ^2=q := Real.sq_sqrt q0.le
  have rp : 0<ρ := Real.sqrt_pos.mpr q0
  have rl : ρ<1 := by nlinarith
  let B := 1+|s 0|+|s 1|/ρ
  have bp : 0<B := by dsimp [B]; positivity
  refine ⟨B,ρ,bp,rp,rl,fun m=>?_⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp only [pow_zero,mul_one];dsimp [B];linarith [le_abs_self (s 0),div_nonneg (abs_nonneg (s 1)) rp.le]
    | succ m =>
      cases m with
      | zero =>
        rw [pow_one]
        dsimp [B];rw [add_mul,div_mul_cancel₀ _ rp.ne'];nlinarith [le_abs_self (s 1),mul_nonneg (abs_nonneg (s 0)) rp.le]
      | succ m =>
        change s (m+2) ≤ B*ρ^(m+2)
        rw [pow_add,sq,←mul_assoc]
        exact (step m).trans (mul_le_mul_of_nonneg_right (ih m (by omega)) q0.le)

theorem tilted_total (A n : ℕ) (f : Word → ℝ) (θ : ℝ) (w : Word) :
    total A (fun v=>θ-f v) n w = n*θ - total A f n w := by
  induction n generalizing w with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Nat.cast_succ];ring

/-- Two-block induction on the original raw window. Condition on the preceding
prefix, pay the deterministic floor for the skipped block, then apply the
one-sided conditional drift to the following block. -/
theorem aligned_tail {P : Family} (S : System P) (hP : Stationary P)
    (A : ℕ) (hA : S.h ∣ A) (gap : S.G ≤ A) (f : Word → ℝ) (L θ : ℝ)
    (floor : ∀ w, w.length = A → -L ≤ f w)
    (avg : ∀ i, 2*θ+2*L+1 ≤ S.c*((∑ y : Raw A, marginal (S.phases i) A y*f (List.ofFn y)) + L)) :
    ∃ B ρ : ℝ, 0<B ∧ 0<ρ ∧ ρ<1 ∧ ∀ m,
      (∑ x : Raw (m*A), if total A f m (List.ofFn x) ≤ m*θ then marginal P (m*A) x else 0) ≤ B*ρ^m := by
  let Z := fun y : Raw A => 2*θ+L-f (List.ofFn y)
  obtain ⟨t,q,tp,q0,q1,moment⟩ := conditional_moment hP A S.h Z (conditional_drift S hP A hA gap f L θ floor avg)
  let F := fun w => θ-f w
  let s := sums P A F (-t)
  have short (x : Raw A) : total A F 1 (List.ofFn x) = θ-f (List.ofFn x) := by
    simp [F,total,List.take_of_length_le (l:=List.ofFn x) (by simp : (List.ofFn x).length ≤ A)]
  have step (m) : s (m+2) ≤ s m*q := by
    change sums P A F (-t) (m+1+1) ≤ _
    rw [sums_eq_words];simp only [neg_neg]
    let RHS := fun (a b : ℕ) => ∑ x : Raw (m*A),∑ z : Raw a,∑ y : Raw b,
      mass P (List.ofFn x++List.ofFn z++List.ofFn y)*Real.exp (t*(total A F m (List.ofFn x)+total A F 1 (List.ofFn z)+total A F 1 (List.ofFn y)))
    change RHS (1*A) (1*A) ≤ _
    rw [Nat.one_mul];dsimp only [RHS]
    let V := fun x : Raw (m*A) => Real.exp (t*total A F m (List.ofFn x))
    calc
      _ ≤ ∑ x : Raw (m*A),∑ z : Raw A,∑ y : Raw A, mass P (List.ofFn x++List.ofFn z++List.ofFn y) *
          (V x * Real.exp (t*Z y)) := by
        apply sum_le_sum;intro x _;apply sum_le_sum;intro z _;apply sum_le_sum;intro y _
        apply mul_le_mul_of_nonneg_left _ (P _).property.1
        dsimp [V];rw [← Real.exp_add,←mul_add]
        apply Real.exp_le_exp.mpr;apply mul_le_mul_of_nonneg_left _ tp.le
        rw [short,short];dsimp [Z];linarith [floor (List.ofFn z) (by simp)]
      _ ≤ ∑ x : Raw (m*A), marginal P (m*A) x * V x * q := by
        apply sum_le_sum;intro x _
        rw [sum_comm]
        simp only [← sum_mul]
        change (∑ y : Raw A, joint P A (List.ofFn x) (List.ofFn y)*(V x*Real.exp (t*Z y))) ≤ _
        simp only [mul_left_comm (joint P A _ _) (V x),←mul_sum]
        have h := moment (List.ofFn x) (by simp [dvd_mul_of_dvd_right hA])
        exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by dsimp [marginal];ring)
      _ = _ := by simp only [s,V,sums,neg_neg,←sum_mul]
  obtain ⟨B,ρ,bp,rp,rl,sm⟩ := two_step s q q0 q1 step
  refine ⟨B,ρ,bp,rp,rl,fun m=> le_trans ?_ (sm m)⟩
  apply sum_le_sum;intro x _
  change (if _ then _ else _) ≤ marginal P (m*A) x * Real.exp (-(-t)*total A F m (List.ofFn x))
  rw [neg_neg,tilted_total]
  split_ifs with h
  · have e := Real.one_le_exp_iff.mpr (mul_nonneg tp.le (sub_nonneg.mpr h))
    exact (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left e (marginal_nonneg P _ _))
  · exact mul_nonneg (marginal_nonneg P _ _) (Real.exp_pos _).le

end
end BDC.PhaseChunk
