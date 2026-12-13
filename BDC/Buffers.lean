import BDC.Source

/-! TIT Lemma 1 / ISIT (2), for finite left and right exterior atoms. -/
namespace BDC.Source
open BDC.Cylinders
noncomputable section

/-- Probability of the visible left, core and right words when the two intervening
raw buffers are unspecified. Both buffers are summed out. -/
def triple (P : Family) (i j : ℕ) (u w v : Word) : ℝ :=
  ∑ z : Fin j → Bool, joint P i u (w ++ List.ofFn z ++ v)

theorem triple_bounds {P : Family} {g i j : ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (b : ProductBounds P g c C) (hi : g ≤ i) (hj : g ≤ j) (u w v : Word) :
    c^2 * mass P u * mass P w * mass P v ≤ triple P i j u w v ∧
    triple P i j u w v ≤ C^2 * mass P u * mass P w * mass P v := by
  let zword := fun z : Fin j → Bool => w ++ List.ofFn z ++ v
  have hw := b j hj w v
  have low : c * mass P u * joint P j w v ≤ triple P i j u w v := by
    unfold triple joint
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => (b i hi u (zword z)).1
  have high : triple P i j u w v ≤ C * mass P u * joint P j w v := by
    unfold triple joint
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => (b i hi u (zword z)).2
  constructor
  · calc
      _ = c * mass P u * (c * mass P w * mass P v) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hw.1 (mul_nonneg hc.le (P u).property.1)).trans low
  · calc
      _ ≤ _ := high.trans (mul_le_mul_of_nonneg_left hw.2 (mul_nonneg hC.le (P u).property.1))
      _ = _ := by ring

/-- The probability of the two exteriors is the cylinder pair with a single
unconstrained gap containing both buffers and the entire core. Conditional
probabilities are asserted only on a positive-mass exterior atom. -/
theorem conditional_core_bounds {P : Family} {g i j : ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (b : ProductBounds P g c C) (hi : g ≤ i) (hj : g ≤ j) (u w v : Word)
    (he : 0 < joint P (i+w.length+j) u v) :
    (c^2/C) * mass P w ≤ triple P i j u w v / joint P (i+w.length+j) u v ∧
    triple P i j u w v / joint P (i+w.length+j) u v ≤ (C^2/c) * mass P w := by
  have h := triple_bounds hc hC b hi hj u w v
  have e := b (i+w.length+j) (by omega) u v
  have hlow : 0 ≤ c^2/C * mass P w := mul_nonneg (div_nonneg (sq_nonneg c) hC.le) (P w).property.1
  have hhi : 0 ≤ C^2/c * mass P w := mul_nonneg (div_nonneg (sq_nonneg C) hc.le) (P w).property.1
  constructor
  · apply (le_div_iff₀ he).mpr
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left e.2 hlow
      _ = c^2 * mass P u * mass P w * mass P v := by field_simp
      _ ≤ _ := h.1
  · apply (div_le_iff₀ he).mpr
    calc
      _ ≤ _ := h.2
      _ = C^2/c * mass P w * (c * mass P u * mass P v) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left e.1 hhi

/-- Finite-cylinder one-sided domination under conditioning on a supported word. -/
theorem conditional_outward_upper {P : Family} {g j : ℕ} {c C : ℝ}
    (b : ProductBounds P g c C) (hj : g ≤ j) (u w : Word) (hw : 0 < mass P w) :
    joint P j u w / mass P w ≤ C * mass P u :=
  (div_le_iff₀ hw).mpr (b j hj u w).2

end
end BDC.Source
