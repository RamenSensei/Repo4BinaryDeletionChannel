import BDC.Chunk

namespace BDC.Chunk
open BDC.BlockVariance BDC.Cylinders BDC.Source BDC.Rate BDC.Information Finset
noncomputable section

private theorem abs_from_square {X : Type*} [Fintype X] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (ht : ∑ x, p x = 1) (f : X → ℝ) {a : ℝ} (ha : 0 < a) :
    ∑ x, p x*|f x| ≤ a + (∑ x, p x*f x^2)/a := by
  calc
    _ ≤ ∑ x, p x*(a + (f x)^2/a) := by
      apply sum_le_sum; intro x _
      apply mul_le_mul_of_nonneg_left _ (hp x)
      suffices (|f x|-a)*a ≤ f x^2 by linarith [(le_div_iff₀ ha).mpr this]
      nlinarith [sq_abs (f x),sq_nonneg (|f x|-a)]
    _ = _ := by simp only [mul_add,mul_div_assoc',sum_add_distrib,← sum_mul,← sum_div,ht,one_mul]

/-- From a single lower comparison gap, centered scores on *all* consecutive
A-blocks have arbitrarily small expected absolute average on arbitrarily long windows. -/
theorem whole_mean_small (P : Family) (hP : Stationary P) {g₀ : ℕ} {c C : ℝ}
    (bounds : ProductBounds P g₀ c C) (hc : 0 < c) (hc1 : c ≤ 1)
    (A g : ℕ) (hg : g₀ ≤ g*A) (f : Word → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (bound : ∀ w, w.length ≤ A → |f w| ≤ M)
    (mean0 : ∑ x : Raw A, marginal P A x * f (List.ofFn x) = 0)
    (minLen : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ W ≥ minLen, 0 < W ∧
      (∑ x : Raw (W*A), marginal P (W*A) x * |total A f W (List.ofFn x)|) < W*ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (minLen:ℝ) (2*g*M/ε))
  have nmin : minLen < n := by exact_mod_cast (lt_of_le_of_lt (le_max_left ..) hn)
  have ng : 2*g*M < n*ε := (div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt hn)
  let a := (n:ℝ)*ε/4
  have hn0 : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le minLen).trans_lt nmin
  have a0 : 0 < a := by dsimp [a]; positivity
  let F := fun x : Raw (n*A) => total A f n (List.ofFn x)
  have comp : ProductBounds P (g*A) c C := fun j hj => bounds j (hg.trans hj)
  obtain ⟨k,hk⟩ := small_chunk_variance P hP hc hc1 comp F (total_centered P hP A f mean0 n)
    (a*a) (mul_pos a0 a0)
  let V := pruned (n*A) (g*A) F k
  let N := width (n*A) (g*A) k
  let W := width n g k
  have dims : N = W*A := width_mul n g A k
  have wmin : 2^k*n ≤ W := by
    have e := width_formula n g k
    have t : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
    dsimp [W]; nlinarith [Nat.mul_le_mul_right g t]
  have wn : n ≤ W := le_trans (Nat.le_mul_of_pos_left n (pow_pos (by decide) _)) wmin
  refine ⟨W,nmin.le.trans wn,(Nat.zero_le _).trans_lt (nmin.trans_le wn),?_⟩
  have l1 := abs_from_square (marginal P N) (marginal_nonneg P N) (marginal_total P hP N) V a0
  have small : (∑ x, marginal P N x * |V x|) < 2*a := by
    have v : (∑ x, marginal P N x * (V x)^2)/a < a := (div_lt_iff₀ a0).mpr hk
    linarith
  have pt (x : Raw N) : |total A f W (List.ofFn x)| ≤ (2:ℝ)^k * |V x| + ((2:ℝ)^k-1)*g*M := by
    have s := skipped_score A n g f M bound k x
    have b := abs_add_le (total A f W (List.ofFn x) - (2:ℝ)^k*V x) ((2:ℝ)^k*V x)
    rw [sub_add_cancel,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k)] at b
    change |total A f W (List.ofFn x)-(2:ℝ)^k*V x| ≤ _ at s
    linarith
  have e : (∑ x, marginal P N x * |total A f W (List.ofFn x)|) ≤
      (2:ℝ)^k*(∑ x,marginal P N x*|V x|) + ((2:ℝ)^k-1)*g*M := by
    calc
      _ ≤ ∑ x, marginal P N x * ((2:ℝ)^k*|V x| + ((2:ℝ)^k-1)*g*M) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (pt x) (marginal_nonneg P N x)
      _ = _ := by simp only [mul_add,sum_add_distrib,mul_left_comm (marginal P N _)
                                  ((2:ℝ)^k),← mul_sum,← sum_mul,marginal_total P hP,one_mul]
  rw [← dims]
  have castW : (2:ℝ)^k*n ≤ W := by exact_mod_cast wmin
  have p := mul_lt_mul_of_pos_left small (by positivity : 0 < (2:ℝ)^k)
  have p' := mul_lt_mul_of_pos_left ng (by positivity : 0 < (2:ℝ)^k)
  dsimp [a] at p
  nlinarith [mul_le_mul_of_nonneg_right castW hε.le, mul_nonneg (Nat.cast_nonneg g) hM]

end
end BDC.Chunk
