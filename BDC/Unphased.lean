import BDC.PatchScore
import BDC.BothCharge

namespace BDC.Unphased
open BDC.Channel BDC.Information BDC.Source BDC.Rate BDC.Thinning BDC.RawGrid BDC.Variational
open BDC.Cylinders (Stationary Family mass)
noncomputable section

/-- All input-dependent steps of ordinary Theorem 1 are proved for every
positive-rate source at its actual deletion parameter. -/
theorem positive_rate_exclusion {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family) (hP : Stationary P)
    (hr : 0 < rate d P) (g : ℕ) {c C : ℝ} (hc : 0<c) (hcc : c≤C) (hb : ProductBounds P g c C) :
    rate d P < capacity d := by
  have hC := hc.trans_le hcc
  have base := hb g le_rfl [] []
  have empty : joint P g [] [] = 1 := by simpa [joint,marginal] using marginal_total P hP g
  rw [hP.1,empty] at base
  simp only [mul_one] at base
  have letters (b : Bool) : 0 < mass P [b] := by
    by_contra! h
    have z := unary_rate hd.le hd1.le P hP b (le_antisymm h (P _).property.1)
    linarith
  obtain ⟨H,hH,seam⟩ := BDC.SeamBound.uniform_seam hd hd1 P hP g hc base.1 base.2 hb letters hr
  obtain ⟨D,_,old⟩ := BDC.BothCharge.grid_old hd hd1 P hP g hc base.1 base.2 hb letters hr
  obtain ⟨A,rows⟩ := BDC.PatchScore.row_estimates hd hd1 P hP g hc hC hb letters (old g le_rfl)
  obtain ⟨H',S,hH',seam',gr⟩ := geometry_of_rows P hP g hc hC hb hH seam rows
  let l := c^2/C
  let U := C^2/c
  let cost := (U/l)*(1+(1/20:ℝ))/Real.log 2
  have hl : 0 < l := div_pos (sq_pos_of_pos hc) hC
  have hU : 0 < U := div_pos (sq_pos_of_pos hC) hc
  obtain ⟨J,K,hlen,hJ,hK,gap⟩ := BDC.Contrast.unbounded_supported_contrast hd hd1 P hP g hc hC hb letters hH' seam' (max 0 (S+cost))
  have scorepos := (le_max_left 0 (S+cost)).trans_lt gap
  have ne : J ≠ K := by rintro rfl; simp at scorepos
  have hw : 0 < J.length+2*g := by
    have lj : 0 < J.length := by
      by_contra! nh
      exact ne ((List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero nh)).trans
        (List.length_eq_zero_iff.mp (by omega : K.length=0)).symm)
    omega
  obtain ⟨hθ,hθ',_⟩ := propensity hJ hK (by norm_num : 0<(1/20:ℝ)) (by norm_num : (1/20:ℝ)<1)
  have gr' := grid_rate hd hd1 P hP g hc hC hb letters hH' seam' hw J hθ.le hθ' hU.le hl (gr J K hlen ne hJ hK)
  have sg := (le_max_right 0 (S+cost)).trans_lt gap
  have net : 0 < rowScore d (1-d) (retained d P) K-rowScore d (1-d) (retained d P) J-S-cost := by linarith
  exact (lt_add_of_pos_right (rate d P) (div_pos (mul_pos (mul_pos hθ hJ) net) (Nat.cast_pos.mpr hw))).trans_le gr'

theorem product_of_positive_capacity
    (positive : ∀ {d : ℝ}, 0 < d → d < 1 → 0 < capacity d) : BDC.Claims.ProductNonattainment := by
  intro d hd hd1 P hP hyp
  obtain ⟨g,c,C,hc,hcC,hb⟩ := hyp
  by_cases hr : 0 < rate d P
  · exact positive_rate_exclusion hd hd1 P hP hr g hc hcC hb
  · exact (le_of_not_gt hr).trans_lt (positive hd hd1)

end
end BDC.Unphased
