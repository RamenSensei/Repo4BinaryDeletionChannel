import BDC.MaskWindow
namespace BDC.MaskWindow
open BDC.Information BDC.Source BDC.Channel
open BDC.Cylinders (Stationary Family)

theorem weight_nonneg {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) {n : Nat} (x : Raw n) :
    0 ≤ maskWeight d r x := Finset.prod_nonneg (fun i _ => by split <;> assumption)

theorem law_nonneg {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (P : Family) (n : Nat) (z : Raw n × Raw n) :
    0 ≤ maskLaw (marginal P n) d r z := mul_nonneg (marginal_nonneg P _ _) (weight_nonneg hd hr _)

theorem law_total {d r : ℝ} (hdr : d+r=1) (P : Family) (hP : Stationary P) (n : Nat) :
    ∑ z, maskLaw (marginal P n) d r z = 1 := by
  rw [Fintype.sum_prod_type]; simp [maskLaw,← Finset.mul_sum,mask_total _ hdr,marginal_total P hP]

theorem E_mono {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (P : Family) (n : Nat) (f g : Sites → ℝ)
    (h : ∀ s, f s ≤ g s) : E d r P n f ≤ E d r P n g := by
  apply Finset.sum_le_sum; intro x _
  apply mul_le_mul_of_nonneg_left _ (marginal_nonneg P _ _)
  apply Finset.sum_le_sum; intro b _
  exact mul_le_mul_of_nonneg_left (h _) (weight_nonneg hd hr _)

theorem E_add (d r : ℝ) (P : Family) (n : Nat) (f g : Sites → ℝ) :
    E d r P n (fun s => f s+g s) = E d r P n f + E d r P n g := by
  simp only [E,maskAvg,mul_add,Finset.sum_add_distrib]

theorem E_sum {ι : Type*} (d r : ℝ) (P : Family) (n : Nat) (S : Finset ι) (f : ι → Sites → ℝ) :
    E d r P n (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, E d r P n (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [E,maskAvg]
  | insert i S hi ih => simp only [Finset.sum_insert hi,E_add,ih]

end BDC.MaskWindow
