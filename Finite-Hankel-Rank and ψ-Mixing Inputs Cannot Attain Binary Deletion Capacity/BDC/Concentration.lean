import BDC.ChunkTail

namespace BDC.Chunk
open BDC.BlockVariance BDC.Cylinders BDC.Source BDC.Rate BDC.Information Finset
noncomputable section

private theorem recursion_bound (F : ℕ → ℝ) (N : ℕ) (hN : 0 < N)
    (step : ∀ n, F (N+n) ≤ F n) : ∃ K : ℝ, 0 < K ∧ ∀ n, F n ≤ K := by
  let K := 1+∑ i ∈ range N, |F i|
  have k0 : 0 < K := by dsimp [K]; positivity
  refine ⟨K,k0,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < N
    · have h' := single_le_sum (f:=fun i => |F i|) (fun i (_ : i ∈ range N) => abs_nonneg (F i)) (mem_range.mpr h)
      dsimp [K]; linarith [le_abs_self (F n)]
    · have eq : N+(n-N) = n := by omega
      exact (eq ▸ step (n-N)).trans (ih _ (by omega))

theorem lower_tail (P : Family) (hP : Stationary P) {g₀ : ℕ} {c C : ℝ}
    (bounds : ProductBounds P g₀ c C) (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C)
    (A g : ℕ) (hg : g₀ ≤ g*A) (f : Word → ℝ) (M : ℝ) (hM : 0 < M)
    (bound : ∀ w, w.length ≤ A → |f w| ≤ M)
    (mean0 : ∑ x : Raw A, marginal P A x * f (List.ofFn x) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧ ∀ n,
      (∑ x : Raw (n*A), if total A f n (List.ofFn x) ≤ -(n:ℝ)*ε then marginal P (n*A) x else 0)
        ≤ K * Real.exp (-b*n) := by
  classical
  let L := 2*(Real.log (2*C)+2)/ε
  have lg : 0 ≤ Real.log (2*C) := Real.log_nonneg (by linarith)
  have Lpos : 0 < L := by dsimp [L]; positivity
  obtain ⟨minW,hmin⟩ := exists_nat_gt (2*g*M/ε)
  obtain ⟨W,hW,W0,hm⟩ := whole_moment P hP bounds hc hc1 A g hg f M hM bound mean0 minW L 1 Lpos.le zero_lt_one
  have w0 : 0 < (W:ℝ) := by exact_mod_cast W0
  have wg0 : 0 < ((W:ℝ)+g) := by positivity
  have small := (div_lt_iff₀ hε).mp (hmin.trans_le (by exact_mod_cast hW : (minW:ℝ) ≤ W))
  let t := L/W
  let b := 1/((W:ℝ)+g)
  have tp : 0 < t := div_pos Lpos w0
  have bp : 0 < b := one_div_pos.mpr wg0
  have te : t*W = L := div_mul_cancel₀ _ w0.ne'
  have be : b*(W+g) = 1 := one_div_mul_cancel wg0.ne'
  have hL : L*ε = 2*(Real.log (2*C)+2) := div_mul_cancel₀ _ hε.ne'
  have mc : sums P A f t W ≤ 2 := by
    have eq (z : ℝ) : -t*z = -L*(z/W) := by dsimp [t];ring
    simpa only [sums,eq,one_add_one_eq_two] using hm.le
  let D := -t*ε+b
  let F := fun n : ℕ => Real.exp (D*n)*sums P A f t n
  have nn (n) : 0 ≤ sums P A f t n := sum_nonneg (fun x _ => mul_nonneg (marginal_nonneg P _ x) (Real.exp_pos _).le)
  have de : D*((W:ℝ)+g)+t*(g*M) ≤ - Real.log (2*C) := by
    have gsmall := mul_le_mul_of_nonneg_left small.le tp.le
    have tge : 0 ≤ t*ε*g := by positivity
    dsimp [D]; nlinarith only [be,te,hL,gsmall,tge,congrArg (·*ε) te]
  have coeff : Real.exp (D*(W+g)) * (Real.exp (t*(g*M))*C*sums P A f t W) ≤ 1 := by
    calc
      _ ≤ Real.exp (D*(W+g)) * (Real.exp (t*(g*M))*C*2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mc (by positivity)) (Real.exp_pos _).le
      _ = Real.exp (D*(W+g)+t*(g*M))*(2*C) := by rw [Real.exp_add];ring
      _ ≤ Real.exp (- Real.log (2*C))*(2*C) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr de) (by linarith)
      _ = 1 := by rw [Real.exp_neg,Real.exp_log (by linarith)];field_simp
  have Fstep (n : ℕ) : F (W+g+n) ≤ F n := by
    have s := sums_split P bounds A g W n hg f M t tp.le bound
    dsimp only [F]
    simp only [Nat.cast_add,mul_add D ((W:ℝ)+g),Real.exp_add]
    calc
      _ ≤ Real.exp (D*(W+g))*Real.exp (D*n) * (Real.exp (t*(g*M))*C*sums P A f t W*sums P A f t n) :=
        mul_le_mul_of_nonneg_left s (by positivity)
      _ = (Real.exp (D*(W+g))*(Real.exp (t*(g*M))*C*sums P A f t W))*(Real.exp (D*n)*sums P A f t n) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right coeff (mul_nonneg (Real.exp_pos _).le (nn n))).trans_eq (one_mul _)
  obtain ⟨K,k0,hF⟩ := recursion_bound F (W+g) (by omega) Fstep
  refine ⟨K,b,k0,bp,fun n => ?_⟩
  have mark : (∑ x : Raw (n*A), if total A f n (List.ofFn x) ≤ -(n:ℝ)*ε then marginal P (n*A) x else 0) ≤
      Real.exp (-t*(n*ε))*sums P A f t n := by
    unfold sums; rw [mul_sum]; apply sum_le_sum; intro x _
    have hs := marginal_nonneg P (n*A) x
    rw [mul_left_comm]
    split_ifs with h
    · apply (mul_one _).symm.le.trans
      apply mul_le_mul_of_nonneg_left _ hs
      rw [← Real.exp_add,Real.one_le_exp_iff]
      nlinarith [mul_le_mul_of_nonneg_left h tp.le]
    · positivity
  apply mark.trans
  calc
    _ = F n * Real.exp (-b*n) := by dsimp [F,D]; rw [mul_right_comm _ (sums ..), ← Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right (hF n) (Real.exp_pos _).le

end
end BDC.Chunk
