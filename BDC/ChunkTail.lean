import BDC.ChunkMoment

namespace BDC.Chunk
open BDC.BlockVariance BDC.Cylinders BDC.Source BDC.Rate BDC.Information Finset
noncomputable section

def sums (P : Family) (A : ℕ) (f : Word → ℝ) (t : ℝ) (n : ℕ) :=
  ∑ x : Raw (n*A), marginal P (n*A) x * Real.exp (-t*total A f n (List.ofFn x))

private theorem sum_pair' {n m : ℕ} (f : Raw (n+m) → ℝ) :
    ∑ t, f t = ∑ u : Raw n, ∑ v : Raw m, f (Fin.append u v) :=
  ((Fin.appendEquiv n m).sum_comp f).symm.trans (Fintype.sum_prod_type ..)

private def sumAt (P : Family) (n : ℕ) (f : Word → ℝ) :=
  ∑ x : Raw n, mass P (List.ofFn x)*f (List.ofFn x)

theorem sums_eq_words (P : Family) (A n g m : ℕ) (f : Word → ℝ) (t : ℝ) :
    sums P A f t (n+g+m) =
      ∑ x : Raw (n*A), ∑ z : Raw (g*A), ∑ y : Raw (m*A),
        mass P (List.ofFn x++List.ofFn z++List.ofFn y) *
          Real.exp (-t*(total A f n (List.ofFn x)+total A f g (List.ofFn z)+total A f m (List.ofFn y))) := by
  change sumAt P ((n+g+m)*A) (fun w => Real.exp (-t*total A f (n+g+m) w)) = _
  simp only [Nat.add_mul]
  unfold sumAt
  rw [sum_pair']
  rw [sum_pair']
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro z _
  apply sum_congr rfl; intro y _
  simp only [List.ofFn_fin_append]
  rw [total_append A f (n+g) m _ _ (by simp [Nat.add_mul]),
    total_append A f n g _ _ (by simp)]

theorem sums_split (P : Family) {g₀ : ℕ} {c C : ℝ} (bounds : ProductBounds P g₀ c C)
    (A g n m : ℕ) (hg : g₀ ≤ g*A) (f : Word → ℝ) (M t : ℝ) (ht : 0 ≤ t)
    (bound : ∀ w, w.length ≤ A → |f w| ≤ M) :
    sums P A f t (n+g+m) ≤ Real.exp (t*(g*M))*C*sums P A f t n*sums P A f t m := by
  let V := fun j (x : Raw (j*A)) => Real.exp (-t*total A f j (List.ofFn x))
  let D := Real.exp (t*(g*M))
  have gap (z : Raw (g*A)) : V g z ≤ D := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (total_bound A f M bound g _)) ht
  have Ppos (x) : 0 ≤ mass P x := (P x).property.1
  have v0 (n x) : 0 ≤ V n x := (Real.exp_pos _).le
  have d0 : 0 ≤ D := (Real.exp_pos _).le
  rw [sums_eq_words]
  let w := fun x : Raw (n*A) => List.ofFn x
  let v := fun y : Raw (m*A) => List.ofFn y
  have pair (x : Raw (n*A)) (y : Raw (m*A)) :
      (∑ z : Raw (g*A), mass P (w x++List.ofFn z++v y) * (V n x*V g z*V m y)) ≤
      D*C*(mass P (w x)*V n x)*(mass P (v y)*V m y) := by
    calc
      _ ≤ ∑ z : Raw (g*A), mass P (w x++List.ofFn z++v y) * (V n x*D*V m y) := by
        apply sum_le_sum; intro z _
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gap z) (v0 n x)) (v0 m y)) (Ppos _)
      _ = joint P (g*A) (w x) (v y) * (V n x*D*V m y) := by rw [← sum_mul]; rfl
      _ ≤ (C*mass P (w x)*mass P (v y))*(V n x*D*V m y) :=
        mul_le_mul_of_nonneg_right (bounds _ hg _ _).2 (by positivity)
      _ = _ := by ring
  simp only [mul_add,Real.exp_add]
  calc
    _ ≤ ∑ x : Raw (n*A), ∑ y : Raw (m*A), D*C*(mass P (w x)*V n x)*(mass P (v y)*V m y) := by
      apply sum_le_sum; intro x _
      rw [sum_comm]
      exact sum_le_sum (fun y _ => pair x y)
    _ = _ := by simp only [← mul_sum, ← sum_mul,sums,marginal,w,v,V,D]

end
end BDC.Chunk
