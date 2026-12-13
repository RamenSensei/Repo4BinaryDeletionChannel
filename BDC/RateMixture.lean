import BDC.Capacity

/-! A finite hidden component costs at most its entropy in an unmarked block.
The overhead vanishes per input bit for the stationary information rate. -/
namespace BDC.RateMixture
open BDC.Channel BDC.Information BDC.Source BDC.Rate BDC.Subadditivity BDC.Cylinders Filter
open scoped BigOperators Topology
noncomputable section

private def blend {I X : Type} [Fintype I] (w : I → ℝ) (q : I → X → ℝ) (x : X) := ∑ i, w i * q i x

private def pushRow {X Y : Type} [Fintype X] (q : X → ℝ) (K : X → Y → ℝ) (y : Y) := ∑ x, q x * K x y

private theorem lin {I X Y : Type} [Fintype I] [Fintype X] (w : I → ℝ) (q : I → X → ℝ)
    (K : X → Y → ℝ) (y : Y) : pushRow (blend w q) K y = blend w (fun i => pushRow (q i) K) y := by
  simp only [blend,pushRow,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

private theorem entropy_sum {I : Type} [Fintype I] (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Real.negMulLog (∑ i, a i) ≤ ∑ i, Real.negMulLog (a i) := by
  simp only [Real.negMulLog,neg_mul,← Finset.sum_neg_distrib,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rcases (ha i).eq_or_lt with h | h
  · simp [← h]
  · exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.log_le_log h (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i))) h.le)

private def ent {X : Type} [Fintype X] (q : X → ℝ) := ∑ x, Real.negMulLog (q x)

private theorem entropy_blend {I X : Type} [Fintype I] [Fintype X] (w : I → ℝ) (q : I → X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i x, 0 ≤ q i x) (total : ∀ i, ∑ x, q i x = 1) :
    ent (blend w q) ≤ (∑ i, w i * ent (q i)) + ent w := by
  calc
    _ ≤ ∑ x, ∑ i, Real.negMulLog (w i * q i x) := Finset.sum_le_sum (fun x _ =>
      entropy_sum _ (fun i => mul_nonneg (hw _) (hq _ _)))
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Real.negMulLog_mul,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,total,one_mul,ent]
      ring

private theorem info_entropy (d r : ℝ) {n : ℕ} (p : Raw n → ℝ) :
    mutualInfoBits d r p * Real.log 2 = ent (pushRow p (Krow d r)) -
      ∑ x, p x * ent (Krow d r x) := by
  rw [mutualInfoBits,← sum_out,Finset.sum_mul]
  simp only [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,ent,Krow]

private theorem block_blend {I : Type} [Fintype I] {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) {n : ℕ} (q : I → Raw n → ℝ) (hq : ∀ i x, 0 ≤ q i x)
    (total : ∀ i, ∑ x, q i x = 1) :
    mutualInfoBits d (1-d) (blend w q) ≤ (∑ i, w i * mutualInfoBits d (1-d) (q i)) + ent w / Real.log 2 := by
  let K := Krow (n := n) d (1-d)
  have he := entropy_blend w (fun i => pushRow (q i) K) hw
    (fun i y => Finset.sum_nonneg fun x _ => mul_nonneg (hq i x) (row_nonneg _ _ hd (sub_nonneg.mpr hd1) _ _))
    (fun i => by simp only [pushRow]; rw [Finset.sum_comm]; simp only [← Finset.mul_sum,K,Krow_total (by ring : d+(1-d)=1),mul_one,total])
  have out : pushRow (blend w q) K = blend w (fun i => pushRow (q i) K) := funext (lin _ _ _)
  have rows : ∑ x, blend w q x * ent (K x) = ∑ i, w i * ∑ x, q i x * ent (K x) := by
    simp only [blend,Finset.sum_mul,Finset.mul_sum,mul_assoc]; rw [Finset.sum_comm]
  apply (mul_le_mul_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
  rw [info_entropy,add_mul,Finset.sum_mul,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  simp_rw [mul_assoc,info_entropy]
  change ent (pushRow (blend w q) K) - _ ≤ (∑ i, w i * (ent (pushRow (q i) K) - ∑ x, q i x * ent (K x))) + _
  rw [out,rows]
  simp only [mul_sub,Finset.sum_sub_distrib]
  linarith

theorem rate_blend_le {I : Type} [Fintype I] {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (P : Family) (hp : Stationary P) (Q : I → Family) (hq : ∀ i, Stationary (Q i))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (mix : ∀ u, mass P u = ∑ i, w i * mass (Q i) u) :
    rate d P ≤ ∑ i, w i * rate d (Q i) := by
  let C := ent w / Real.log 2
  have blocks (n : ℕ) : blockInfo d P n ≤ (∑ i, w i * blockInfo d (Q i) n) + C := by
    have e : marginal P n = blend w (fun i => marginal (Q i) n) := funext fun x => mix (List.ofFn x)
    simpa only [blockInfo,e,C] using block_blend hd hd1 w hw (fun i => marginal (Q i) n)
      (fun i => marginal_nonneg _ _) (fun i => marginal_total _ (hq i) _)
  have conv := tendsto_finsetSum Finset.univ (fun i _ =>
    (tendsto_const_nhds (x := w i)).mul (blockInfo_tends_rate hd hd1 (Q i) (hq i)))
  have top := conv.add (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [add_zero] at top
  apply le_of_tendsto_of_tendsto' (blockInfo_tends_rate hd hd1 P hp) top
  intro n
  simpa only [div_eq_mul_inv,add_mul,Finset.sum_mul,mul_assoc] using div_le_div_of_nonneg_right (blocks n) (Nat.cast_nonneg n)

end
end BDC.RateMixture
