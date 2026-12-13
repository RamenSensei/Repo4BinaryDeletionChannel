import BDC.Outward
import BDC.Probe

namespace BDC.Thinning
open BDC.Cylinders BDC.Source BDC.Information Finset
open scoped ENNReal
noncomputable section

def markedAt (o : ℕ) (y z : Word) : ℝ :=
  if o ≤ z.length ∧ (z.drop o).take y.length = y then 1 else 0

def offsetMass (d : ℝ) (P : Family) (u : Word) (n o : ℕ) (y : Word) : ℝ :=
  ∑ x : Raw n, mass P (u++List.ofFn x) * Channel.expect d (1-d) (List.ofFn x) (markedAt o y)

private theorem start_ind (y z : Word) : start y z = if z.take y.length = y then 1 else 0 := by
  induction y generalizing z with
  | nil => simp [start]
  | cons a y ih =>
    cases z with
    | nil => simp [start]
    | cons b z => by_cases h : a=b <;> simp [h,start,ih,Ne.symm]

private theorem markedAt_ind (o : ℕ) (y z : Word) :
    ENNReal.ofReal (markedAt o y z) = exactSum o (fun t => start (t++y) z) := by
  rw [exact_at_offset,start_ind]
  by_cases h : o ≤ z.length <;> by_cases he : (z.drop o).take y.length = y <;> simp [markedAt,h,he]

private theorem expect_exact (d : E) (x : Word) (n : ℕ) (f : Word → Word → E) :
    Channel.expect d (1-d) x (fun y => exactSum n (fun u => f u y)) =
      exactSum n (fun u => Channel.expect d (1-d) x (f u)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [exactSum,Channel.expect_add,ih]

private theorem marked_nn (o : ℕ) (y z : Word) : 0 ≤ markedAt o y z := by unfold markedAt;split <;> norm_num

theorem offsetMass_eq {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (P : Family) (u : Word) (n o : ℕ) (y : Word) :
    ENNReal.ofReal (offsetMass d P u n o y) =
      offsetWindow (ENNReal.ofReal d) n o (fun v => raw P (u++v)) y := by
  let δ := ENNReal.ofReal d
  have pos (x : Raw n) : 0 ≤ mass P (u++List.ofFn x)*Channel.expect d (1-d) (List.ofFn x) (markedAt o y) := mul_nonneg (P (u++List.ofFn x)).property.1
    (Channel.expect_nonneg d (1-d) hd0 (sub_nonneg.mpr hd1) (List.ofFn x) _ (marked_nn o y))
  rw [offsetMass,ENNReal.ofReal_sum_of_nonneg (fun x _ => pos x)]
  unfold offsetWindow prefixWindow
  simp only [exactSum_fin]
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  rw [ENNReal.ofReal_mul (show 0 ≤ mass P (u++List.ofFn x) from (P _).property.1), ← mul_sum, as_nonneg hd0 (sub_nonneg.mpr hd1) _ _ (marked_nn o y),
    ENNReal.ofReal_sub _ hd0,ENNReal.ofReal_one]
  change raw P (u++List.ofFn x) * _ = raw P (u++List.ofFn x) * _
  congr 1
  simp only [markedAt_ind]
  exact (expect_exact δ (List.ofFn x) o (fun v z => start (v++y) z)).trans (exactSum_fin o _)

theorem real_offset_domination {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (P : Family) (hP : Stationary P) (g : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (bounds : ProductBounds P g c C) (letters : ∀ b : Bool, 0 < mass P [b]) :
    ∃ B : ℝ, 0 < B ∧ ∀ u y n o,
      offsetMass d P u n o y ≤ B*mass P u*retained d P y := by
  obtain ⟨B,hB,h⟩ := finite_offset_domination hd0 hd1 P hP g hc hC bounds letters
  refine ⟨max 1 B.toReal, lt_of_lt_of_le zero_lt_one (le_max_left ..),fun u y n o => ?_⟩
  let δ := ENNReal.ofReal d
  have d1 : δ < 1 := by simpa [δ] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd0.le).mpr hd1
  have fin : read δ y (raw P) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (read_le_empty δ d1 _ (raw_right P hP) y)
  have bd := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top) fin) (h u y n o)
  rw [← offsetMass_eq hd0.le hd1.le] at bd
  have nn : 0 ≤ offsetMass d P u n o y := sum_nonneg (fun x _ => mul_nonneg (P _).property.1
    (Channel.expect_nonneg _ _ hd0.le (sub_nonneg.mpr hd1.le) _ _ (marked_nn o y)))
  simp only [ENNReal.toReal_ofReal nn, ENNReal.toReal_mul, raw, ENNReal.toReal_ofReal (show 0 ≤ mass P u from (P u).property.1)] at bd
  exact bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (P _).property.1) ENNReal.toReal_nonneg)

end
end BDC.Thinning
