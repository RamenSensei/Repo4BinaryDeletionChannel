import BDC.RunCorrect

namespace BDC.RunCapacity
open BDC.Channel BDC.IndependentBlocks BDC.RowSplit BDC.Rate BDC.RunCode BDC.AntiConcentration BDC.BinomialEntropy Finset
noncomputable section

theorem cost_upper {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (dr : d+r=1) (n : ℕ) :
    cost d r n * Real.log 2 ≤ (1/2)*Real.log (n+1:ℝ) + Real.log 4 + 1 := by
  unfold cost entropy
  rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  have eq (k : ℕ) : Real.negMulLog (binMass d r n k) =
      -(binMass d r n k*Real.log (binMass d r n k)) := by simp [Real.negMulLog]
  simp only [eq,sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => binMass d r n k*Real.log (binMass d r n k)) (n+1),sum_bin_test]
  exact entropy_upper hd hr dr n

/-- Strict positivity for every interior deletion probability, obtained here
from an explicit finite code, a true unmarked decoder, and block concatenation. -/
theorem positive {d : ℝ} (hd : 0<d) (hd1 : d<1) : 0 < capacity d := by
  let r := 1-d
  have hr : 0<r := sub_pos.mpr hd1
  let K := Real.log 2 + Real.log 4 + 1 + Real.log 6 / 2
  obtain ⟨t,ht⟩ := exists_nat_gt (max (300/r) (Real.exp (4*K)))
  have large := (div_lt_iff₀ hr).mp ((le_max_left ..).trans_lt ht)
  have ex := (le_max_right ..).trans_lt ht
  have tp : 0 < (t:ℝ) := (Real.exp_pos _).trans ex
  have tn : 0<t := by exact_mod_cast tp
  have lg := Real.log_lt_log (Real.exp_pos _) ex
  rw [Real.log_exp] at lg
  let n := block t
  have np : 0<n := by dsimp [n,block];positivity
  have sz : (n:ℝ)+1 ≤ 6*(t:ℝ)^3 := by
    have one : (1:ℝ) ≤ t^3 := by exact_mod_cast Nat.one_le_pow 3 t tn
    dsimp [n,block];push_cast;nlinarith
  have le := Real.log_le_log (by positivity : 0 < (n:ℝ)+1) sz
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at le
  have bound := cost_upper hd.le hr.le (show d+r=1 by dsimp [r];ring) n
  have gain := finite_gain hd.le hr (show d+r=1 by dsimp [r];ring) t tn large.le
  change _ ≤ blockCapacity d n*Real.log 2 at gain
  have gap : cost d r n < blockCapacity d n := by
    apply (mul_lt_mul_iff_left₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
    dsimp [K] at lg;push_cast at le;nlinarith
  exact (div_pos (sub_pos.mpr gap) (by exact_mod_cast np)).trans_le (finite_block_lower hd.le hd1.le n np)

end
end BDC.RunCapacity
