import BDC.ChunkMean
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace BDC.Chunk
open BDC.BlockVariance BDC.Cylinders BDC.Source BDC.Rate BDC.Information Finset
noncomputable section

/-- Use a chord on a bounded interval to control the moment by the first
absolute moment. The slope may be large but is independent of window length. -/
theorem exp_chord {x M tlt : ℝ} (hM : 0 < M) (hx : |x| ≤ M) (hl : 0 ≤ tlt) :
    Real.exp (-tlt*x) ≤ 1 + (Real.exp (tlt*M)/M)*|x| := by
  let t := |x| / M
  have t0 : 0 ≤ t := div_nonneg (abs_nonneg _) hM.le
  have t1 : t ≤ 1 := (div_le_one hM).mpr hx
  have cv := convexOn_exp.2 (Set.mem_univ (tlt*M)) (Set.mem_univ (0:ℝ)) t0
    (sub_nonneg.mpr t1) (show t + (1-t) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at cv
  have tx : t*(tlt*M) = tlt*|x| := by dsimp [t]; field_simp
  rw [tx] at cv
  have b := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs x) hl)
  rw [mul_neg] at b
  rw [neg_mul]
  have ident : t*Real.exp (tlt*M) = (Real.exp (tlt*M)/M)*|x| := by dsimp [t];ring
  linarith

theorem whole_moment (P : Family) (hP : Stationary P) {g₀ : ℕ} {c C : ℝ}
    (bounds : ProductBounds P g₀ c C) (hc : 0 < c) (hc1 : c ≤ 1)
    (A g : ℕ) (hg : g₀ ≤ g*A) (f : Word → ℝ) (M : ℝ) (hM : 0 < M)
    (bound : ∀ w, w.length ≤ A → |f w| ≤ M)
    (mean0 : ∑ x : Raw A, marginal P A x * f (List.ofFn x) = 0)
    (minLen : ℕ) (tlt ε : ℝ) (hl : 0 ≤ tlt) (hε : 0 < ε) :
    ∃ W ≥ minLen, 0 < W ∧
      (∑ x : Raw (W*A), marginal P (W*A) x *
        Real.exp (-tlt*(total A f W (List.ofFn x)/W))) < 1+ε := by
  let L := Real.exp (tlt*M)/M
  have Lpos : 0 < L := div_pos (Real.exp_pos _) hM
  obtain ⟨W,hw,W0,small⟩ := whole_mean_small P hP bounds hc hc1 A g hg f M hM.le bound mean0
    minLen (ε/L) (div_pos hε Lpos)
  refine ⟨W,hw,W0,?_⟩
  have wpos : (0:ℝ) < W := by exact_mod_cast W0
  let p := marginal P (W*A)
  let v := fun x : Raw (W*A) => total A f W (List.ofFn x)
  have vs (x) : |v x / W| ≤ M := by
    rw [abs_div,abs_of_pos wpos,div_le_iff₀ wpos,mul_comm]
    exact total_bound A f M bound W _
  have cs (x) := exp_chord hM (vs x) hl
  have r : (∑ x, p x * Real.exp (-tlt*(v x/W))) ≤ 1+L*((∑ x, p x*|v x|)/W) := by
    calc
      _ ≤ ∑ x,p x*(1+L*|v x/W|) := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (cs x) (marginal_nonneg P _ _)
      _ = _ := by
        simp only [abs_div,abs_of_pos wpos,mul_add,mul_one,sum_add_distrib,← mul_div_assoc,
          mul_left_comm (p _) L,← sum_div,← mul_sum,p,marginal_total P hP]
  apply r.trans_lt
  apply add_lt_add_right
  rw [← lt_div_iff₀' Lpos,div_lt_iff₀ wpos]
  exact small.trans_eq (mul_comm ..)

end
end BDC.Chunk
