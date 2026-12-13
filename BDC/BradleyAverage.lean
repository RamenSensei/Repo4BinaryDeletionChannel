import BDC.Source

/-! Averaging a product comparison over the translations of one fixed
inner cylinder pair. All weights can be arbitrarily small. -/
namespace BDC.BradleyAverage

open Finset
noncomputable section

theorem weighted_error {X : Type*} [Fintype X] (q p f : X → ℝ)
    (K m : ℝ) (nn : ∀ x, 0 ≤ q x) (bd : ∀ x, q x ≤ K*p x) :
    |(∑ x, q x*f x) - (∑ x, q x)*m| ≤ K * ∑ x, p x*|f x-m| := by
  rw [sum_mul,←sum_sub_distrib,mul_sum]
  calc
    _ ≤ ∑ x, |q x*f x-q x*m| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      rw [←mul_sub,abs_mul,abs_of_nonneg (nn x),←mul_assoc]
      exact mul_le_mul_of_nonneg_right (bd x) (abs_nonneg _)

/-- Swap the time average and the finite experiment. -/
theorem interchange {X : Type*} [Fintype X] (L : ℕ) (q : X → ℝ) (f : Fin L → X → ℝ) :
    (∑ t, ∑ x, q x*f t x)/L = ∑ x, q x*((∑ t, f t x)/L) := by
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun x _ => by rw [←mul_sum,div_eq_mul_inv,mul_assoc]

/-- Comparison for central joint and product samples after averaging. -/
theorem average_compare {X : Type*} [Fintype X] (L : ℕ) (J A D : X → ℝ)
    (F H : Fin L → X → ℝ) (c C : ℝ)
    (cmp : ∀ t,
      c*(∑ x,A x*F t x)*(∑ y,D y*H t y) ≤ ∑ x,J x*(F t x*H t x) ∧
      (∑ x,J x*(F t x*H t x)) ≤ C*(∑ x,A x*F t x)*(∑ y,D y*H t y)) :
    let same := ∑ x,J x*((∑ t,F t x*H t x)/L)
    let independent := ∑ q : X×X,(A q.1*D q.2)*((∑ t,F t q.1*H t q.2)/L)
    c*independent ≤ same ∧ same ≤ C*independent := by
  dsimp only
  rw [←interchange L J (fun t x => F t x*H t x),
    ←interchange L (fun q : X×X => A q.1*D q.2) (fun t q => F t q.1*H t q.2)]
  have fac (t : Fin L) : (∑ q : X×X,(A q.1*D q.2)*(F t q.1*H t q.2)) =
      (∑ x,A x*F t x)*(∑ y,D y*H t y) := by
    rw [Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl;intro x _;rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  simp_rw [fac]
  rw [←mul_div_assoc,←mul_div_assoc]
  constructor
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
    rw [mul_sum];apply sum_le_sum;intro t _
    simpa only [mul_assoc] using (cmp t).1
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
    rw [mul_sum];apply sum_le_sum;intro t _
    simpa only [mul_assoc] using (cmp t).2

/-- Cancel the outer word probabilities only after estimating both averaged
tests. The error is proportional to their product even for very rare words. -/
theorem cancel_errors {M m v a β α same split D e : ℝ}
    (hm : 0 ≤ m) (hM : m ≤ M) (hv : 0 < v) (ha : 0 < a) (hD : 0 ≤ D) (he : 0 ≤ e)
    (hJ : |same - β*α| ≤ (D*v)*e)
    (hI : |split - v*a| ≤ (D*v)*e)
    (cmp : m*split ≤ same ∧ same ≤ M*split) :
    m - ((1+M)*D/a)*e ≤ (β/v)*(α/a) ∧ (β/v)*(α/a) ≤ M + ((1+M)*D/a)*e := by
  have vapos := mul_pos hv ha
  have low := (abs_le.mp hJ).2
  have high := (abs_le.mp hJ).1
  have l := mul_le_mul_of_nonneg_left (abs_le.mp hI).1 hm
  have h := mul_le_mul_of_nonneg_left (abs_le.mp hI).2 (hm.trans hM)
  have size := mul_le_mul_of_nonneg_right hM (mul_nonneg (mul_nonneg hD hv.le) he)
  rw [div_mul_div_comm]
  constructor
  · apply (le_div_iff₀ vapos).mpr
    field_simp [ha.ne']
    nlinarith only [cmp.1,low,l,size]
  · apply (div_le_iff₀ vapos).mpr
    field_simp [ha.ne']
    nlinarith only [cmp.2,high,h]

end
end BDC.BradleyAverage
