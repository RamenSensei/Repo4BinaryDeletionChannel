import BDC.ScoreGain
import BDC.ProbeMean
import BDC.PeriodicScore

namespace BDC.MeanScore
open BDC.Channel BDC.Information BDC.Thinning BDC.Source BDC.Rate BDC.RowSplit BDC.Localization
open BDC.Cylinders (Stationary Family mass)
open Set Filter
open scoped Topology
noncomputable section

def mean (d : ℝ) (P : Family) (Q : Word → ℝ) (n : ℕ) : ℝ :=
  ∑ x, marginal P n x * rowScore d (1-d) Q (List.ofFn x)

def seam (d : ℝ) (P : Family) (n m : ℕ) : ℝ :=
  ∑ x : Raw n, ∑ z : Raw m, mass P (List.ofFn x ++ List.ofFn z) *
    conditionalCutEntropy (seamTable d (1-d) x z) (n+1)

private theorem cNonneg {O : Type*} [Fintype O] (q : O → Nat → ℝ) (N : Nat)
    (hq : ∀ o i, 0 ≤ q o i) : 0 ≤ conditionalCutEntropy q N := by
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  apply Finset.sum_nonneg
  intro o _
  apply Finset.sum_nonneg
  intro i hi
  by_cases hz : q o i = 0
  · simp [hz]
  have hpos := lt_of_le_of_ne (hq o i) (Ne.symm hz)
  have hl := Real.log_le_log hpos (Finset.single_le_sum (fun j (_ : j ∈ Finset.range N) => hq o j) hi)
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hq o i)) (sub_nonpos.mpr hl)

theorem seam_nonneg {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (P : Family) (n m : ℕ) :
    0 ≤ seam d P n m := by
  apply Finset.sum_nonneg; intro x _
  apply Finset.sum_nonneg; intro z _
  apply mul_nonneg (P _).property.1 (cNonneg _ _ ?_)
  intro o i
  apply Finset.sum_nonneg; intro t _
  split
  · exact mul_nonneg (row_nonneg d (1-d) hd (sub_nonneg.mpr hd1) _ _) (row_nonneg d (1-d) hd (sub_nonneg.mpr hd1) _ _)
  · rfl

/-- Average row-score defect equals the average seam entropy, up to log₂ K. -/
theorem mean_defect {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (P : Family) (hP : Stationary P)
    (Q : Word → ℝ) (hq : ∀ y, 0 < Q y) (K : ℝ) (hK : 0 < K)
    (hprod : ∀ y z, Q y * Q z / K ≤ Q (y++z) ∧ Q (y++z) ≤ K * Q y * Q z)
    (n m : ℕ) :
    |mean d P Q (n+m) - mean d P Q n - mean d P Q m - seam d P n m| ≤ bits K := by
  let w (x : Raw n) (z : Raw m) := mass P (List.ofFn x ++ List.ofFn z)
  let s := rowScore d (1-d) Q
  let H (x : Raw n) (z : Raw m) := conditionalCutEntropy (seamTable d (1-d) x z) (n+1)
  let E (x : Raw n) (z : Raw m) := s (List.ofFn (Fin.append x z)) -
    (s (List.ofFn x) + s (List.ofFn z)) - H x z
  have hh (x : Raw n) (z : Raw m) : |E x z| ≤ bits K :=
    rowScore_split_drift hd (sub_nonneg.mpr hd1) (by ring) Q hq K hK hprod x z
  have tot : ∑ x, ∑ z, w x z = 1 := by
    simp only [w,sum_suffix P hP]; exact marginal_total P hP _
  have both : mean d P Q (n+m) = ∑ x, ∑ z, w x z * s (List.ofFn (Fin.append x z)) := by
    unfold mean
    rw [← (Fin.appendEquiv n m).sum_comp (fun x => marginal P (n+m) x * s (List.ofFn x)), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro z _
    change mass P (List.ofFn (Fin.append x z)) * s (List.ofFn (Fin.append x z)) = _
    rw [List.ofFn_fin_append]
  have lhs : ∑ x, ∑ z, w x z * s (List.ofFn x) = mean d P Q n := by
    simp only [← Finset.sum_mul,w,sum_suffix P hP]; rfl
  have rhs : ∑ x, ∑ z, w x z * s (List.ofFn z) = mean d P Q m := by
    rw [Finset.sum_comm]; simp only [← Finset.sum_mul,w,sum_prefix P hP]; rfl
  have heq : ∑ x, ∑ z, w x z * E x z = mean d P Q (n+m)-mean d P Q n-mean d P Q m-seam d P n m := by
    simp only [E,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,← both,lhs,rhs]
    change _ - (_+_) - seam d P n m = _; ring
  rw [← heq]
  calc
    _ ≤ ∑ x, |∑ z, w x z * E x z| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ x, ∑ z, |w x z * E x z| := Finset.sum_le_sum (fun x _ => Finset.abs_sum_le_sum_abs ..)
    _ ≤ ∑ x, ∑ z, w x z * bits K := by
      apply Finset.sum_le_sum; intro x _
      apply Finset.sum_le_sum; intro z _
      have hnon : 0 ≤ w x z := (P _).property.1
      rw [abs_mul, abs_of_nonneg hnon]
      exact mul_le_mul_of_nonneg_left (hh x z) (P _).property.1
    _ = _ := by simp only [← Finset.sum_mul,tot,one_mul]

theorem mean_nat (d : ℝ) (P : Family) (Q : Word → ℝ) (n : Nat) :
    mean d P Q n * Real.log 2 = ∑ x, marginal P n x * BDC.Probe.predictor d (1-d) Q (List.ofFn x) := by
  unfold mean BDC.Probe.predictor rowScore
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_assoc, ← expect_mul_right]
  congr 1
  apply congrArg (expect d (1-d) _)
  funext y
  simp [bits,BDC.Probe.logScore,sub_mul,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

theorem log_length_per_site :
    Tendsto (fun n : ℕ => Real.log (n+1:ℝ) / n) atTop (𝓝 0) := by
  have t := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ))))
  have u := (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have p := t.mul u
  simp only [zero_mul] at p
  apply p.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change Real.log (n+1:ℝ) / (n+1:ℝ) * (1+1/(n:ℝ)) = _
  have h : (0:ℝ)<n := by exact_mod_cast hn
  field_simp [h.ne', show (n+1:ℝ) ≠ 0 by positivity]

/-- Without any seam hypothesis, the retained row-score mean divided by n
already converges to the information rate. -/
theorem mean_tends_rate_positive {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (P : Family) (hP : Stationary P)
    (positive : ∀ y, 0 < retained d P y) :
    Tendsto (fun n : ℕ => mean d P (retained d P) n / n) atTop (𝓝 (rate d P)) := by
  let Q := retained d P
  obtain ⟨Q',hQ',hq'⟩ := retainedFamily_exists hd.le hd1 P hP
  have h0 : Q [] = 1 := (hq' []).symm.trans hQ'.1
  have hcons (w : Word) : Q (w++[false])+Q (w++[true])=Q w := by
    simp only [Q,← hq']; exact (hQ'.2.2 w).symm
  have t := blockInfo_tends_rate hd.le hd1.le P hP
  have lc := log_length_per_site.div_const (Real.log 2)
  have l := t.sub lc
  simp only [zero_div,sub_zero] at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l t
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    have h := BDC.Probe.predictor_mean_lower hd.le (sub_nonneg.mpr hd1.le) (by ring) n _ (marginal_nonneg P n)
      (marginal_total P hP n) Q positive h0 hcons
    rw [← mean_nat] at h
    change blockInfo d P n / n - Real.log (n+1:ℝ) / n / Real.log 2 ≤ mean d P Q n / n
    change blockInfo d P n * Real.log 2 - Real.log (n+1:ℝ) ≤ _ at h
    have hT := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
      (show (blockInfo d P n - mean d P Q n)*Real.log 2 ≤ Real.log (n+1:ℝ) by linarith)
    have hN := div_le_div_of_nonneg_right hT pos.le
    rw [sub_div] at hN
    rw [div_right_comm] at hN
    linarith
  · apply Filter.Eventually.of_forall
    intro n
    have h := BDC.ScoreGain.edited_info_lower (h:=1) hd.le (sub_nonneg.mpr hd1.le) (by ring)
      (marginal P n) (marginal P n) (marginal_nonneg P n) (marginal_nonneg P n) (fun _ h => h)
      (marginal_total P hP n) Q positive zero_lt_one
      (fun y => by simpa using outputMass_le_retained hd.le hd1.le P hP n y hd1)
    simpa [mean,BDC.EditCost.kl,blockInfo] using div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)

theorem mean_tends_rate {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (P : Family) (hP : Stationary P)
    (g : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (bounds : ProductBounds P g c C)
    (letters : ∀ b : Bool, 0 < mass P [b]) :
    Tendsto (fun n : ℕ => mean d P (retained d P) n / n) atTop (𝓝 (rate d P)) := by
  exact mean_tends_rate_positive hd hd1 P hP (BDC.ScoreGain.retained_positive hd hd1 P hP g hc hC bounds letters)

/-- TIT (8) in the stationary, unphased case, conditional only on the uniform
mean old-seam bound from localization. All other slope and reference terms
have been established for the actual deletion channel. -/
theorem mean_within_constant {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (P : Family) (hP : Stationary P)
    (g : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (bounds : ProductBounds P g c C)
    (letters : ∀ b : Bool, 0 < mass P [b]) {D : ℝ} (hD : 0 ≤ D)
    (hseam : ∀ n m, seam d P n m ≤ D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, |mean d P (retained d P) n - n*rate d P| ≤ B := by
  let Q := retained d P
  obtain ⟨l,U,hl,hU,hprod⟩ := retained_product hd hd1 P hP g hc hC bounds letters
  let K := max 1 (max U l⁻¹)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have bK : 0 ≤ bits K := div_nonneg (Real.log_nonneg (le_max_left ..)) (Real.log_nonneg (by norm_num))
  have bprod (x y : Word) : Q x * Q y / K ≤ Q (x++y) ∧ Q (x++y) ≤ K*Q x*Q y := by
    have h := hprod x y
    have qx : 0 ≤ Q x := ENNReal.toReal_nonneg
    have qy : 0 ≤ Q y := ENNReal.toReal_nonneg
    have hk : l⁻¹ ≤ K := (le_max_right ..).trans (le_max_right ..)
    have hu : U ≤ K := (le_max_left ..).trans (le_max_right ..)
    have hlk : 1 ≤ l*K := by
      have hh := mul_le_mul_of_nonneg_left hk hl.le
      rwa [mul_inv_cancel₀ hl.ne'] at hh
    constructor
    · apply (div_le_iff₀ hK).mpr
      have hh := mul_le_mul_of_nonneg_right h.1 hK.le
      nlinarith [mul_le_mul_of_nonneg_right hlk (mul_nonneg qx qy)]
    · exact h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu qx) qy)
  have defect (n m : ℕ) : |mean d P Q (n+m) - mean d P Q n - mean d P Q m| ≤ bits K + D := by
    have h := mean_defect hd.le hd1.le P hP Q (BDC.ScoreGain.retained_positive hd hd1 P hP g hc hC bounds letters) K hK bprod n m
    obtain ⟨lo,hi⟩ := abs_le.mp h
    have hp := seam_nonneg hd.le hd1.le P n m
    have he := hseam n m
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let B := bits K + D
  have hB : 0 ≤ B := add_nonneg bK hD
  obtain ⟨a,ha⟩ := BDC.PeriodicScore.slope_of_defect _ hB defect
  have zero := tendsto_const_div_atTop_nhds_zero_nat B
  have ts : Tendsto (fun n : ℕ => mean d P Q n / n) atTop (𝓝 a) := by
    have lower := (tendsto_const_nhds (x := a)).sub zero
    have upper := (tendsto_const_nhds (x := a)).add zero
    simp only [sub_zero,add_zero] at lower upper
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
    all_goals
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have pos : (0:ℝ)<n := by exact_mod_cast hn
      obtain ⟨lo,hi⟩ := abs_le.mp (ha n)
      change -B ≤ mean d P Q n - n*a at lo
      change mean d P Q n - n*a ≤ B at hi
      first
      | apply (le_div_iff₀ pos).mpr; rw [sub_mul, div_mul_cancel₀ _ pos.ne']; linarith
      | apply (div_le_iff₀ pos).mpr; rw [add_mul, div_mul_cancel₀ _ pos.ne']; linarith
  have eq := tendsto_nhds_unique ts (mean_tends_rate hd hd1 P hP g hc hC bounds letters)
  exact ⟨B,hB, eq ▸ ha⟩

end
end BDC.MeanScore
