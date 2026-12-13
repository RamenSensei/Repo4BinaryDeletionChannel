import BDC.Sliding

namespace BDC.Sliding
open BDC.Rate BDC.Cylinders BDC.Source BDC.Information BDC.ShiftAverage
open Finset Filter
open scoped Topology
noncomputable section

private theorem sumWords_weighted {ι : Type*} [Fintype ι] (k : ℕ) (w : ι → ℝ)
    (F : ι → Word → ℝ) :
    (∑ i, w i * Channel.sumWords k (F i)) = Channel.sumWords k (fun y => ∑ i, w i*F i y) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih => simp only [Channel.sumWords,mul_add,Finset.sum_add_distrib,ih]

private theorem sumWords_mono (k : ℕ) (f h : Word → ℝ) (le : ∀ y, f y ≤ h y) :
    Channel.sumWords k f ≤ Channel.sumWords k h := by
  induction k generalizing f h with
  | zero => exact le []
  | succ k ih => exact add_le_add (add_le_add (le []) (ih _ _ fun w => le (false::w))) (ih _ _ fun w => le (true::w))

theorem info_concave {ι : Type*} [Fintype ι] {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (k : ℕ)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (p : ι → Raw k → ℝ)
    (hp : ∀ i x, 0 ≤ p i x) :
    (∑ i, w i * mutualInfoBits d (1-d) (p i)) ≤
      mutualInfoBits d (1-d) (fun x => ∑ i, w i*p i x) := by
  unfold mutualInfoBits
  rw [sumWords_weighted]
  apply sumWords_mono
  intro y
  let row := fun x : Raw k => Channel.row d (1-d) (List.ofFn x) y
  let m := fun i => outputMass d (1-d) (p i) y
  have linear (F : Raw k → ℝ) :
      ∑ x, (∑ i, w i*p i x)*F x = ∑ i, w i * ∑ x, p i x*F x := by
    simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm
  have hm : outputMass d (1-d) (fun x => ∑ i, w i*p i x) y = ∑ i, w i * m i := linear row
  have jm : ∑ i, w i * Real.negMulLog (m i) ≤ Real.negMulLog (∑ i, w i*m i) := by
    simpa only [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum
      (t:=Finset.univ) (w:=w) (p:=m) (fun i _ => hw i) h1 (fun i _ =>
        Finset.sum_nonneg fun x _ => mul_nonneg (hp i x) (Channel.row_nonneg d (1-d) hd (sub_nonneg.mpr hd1) _ _))
  simp only [hm,← mul_div_assoc,← Finset.sum_div,mul_sub,Finset.sum_sub_distrib, linear]
  exact div_le_div_of_nonneg_right (sub_le_sub_right jm _) (Real.log_nonneg (by norm_num))

theorem tiling_bound {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (P : Family) (hf : OneSided (mass P))
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) :
    blockInfo d P n / n ≤ 2*m*blockCapacity d 1/n +
      blockInfo d (averaged n hn (mass P) hf) m / m := by
  let f := mass P
  let K := blockCapacity d 1
  let a := fun t => info d (shiftBy t f) m
  let b := fun t => info d (shiftBy t f) (n-t)
  have fshift (t : ℕ) := shiftBy_oneSided f hf t
  have k0 : 0 ≤ K := by
    obtain ⟨p,hp,_⟩ := block_optimum d 1
    change 0 ≤ blockCapacity d 1
    rw [hp]
    exact mutualInfo_nonneg hd (sub_nonneg.mpr hd1) _ p.property.1 p.property.2
  have ahead (t : ℕ) (ht : t < n-m) : b t ≤ a t+b (t+m) := by
    have e := split_info hd hd1 _ (fshift t) m (n-(t+m))
    simpa only [a,b,shift_add,show m+(n-(t+m))=n-t by omega] using e
  have edge (t : ℕ) (ht : t ∈ Ico (n-m) n) : b t ≤ (m:ℝ)*K := by
    have ht' := mem_Ico.mp ht
    exact (linear_upper hd hd1 _ (fshift t) _).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show n-t ≤ m by omega)) k0)
  have upper := sum_sliding n m hmn b a K ahead (fun t => info_nonneg hd hd1 _ (fshift t) _) edge
  have lower (t : ℕ) (ht : t ∈ range m) : info d f n ≤ (m:ℝ)*K+b t := by
    have ht' := mem_range.mp ht
    have e := split_info hd hd1 f hf t (n-t)
    rw [Nat.add_sub_of_le (by omega : t ≤ n)] at e
    exact e.trans (add_le_add_left ((linear_upper hd hd1 f hf t).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ht'.le) k0)) _)
  have lowerSum := sum_le_sum lower
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,card_range] at lowerSum
  let μ := fun _ : Fin n => (n:ℝ)⁻¹
  have μpos (i : Fin n) : 0 ≤ μ i := by dsimp [μ]; positivity
  have μ1 : ∑ i, μ i = 1 := by simp [μ,hn.ne']
  have conc := info_concave hd hd1 m μ μpos μ1 (fun i x => shiftBy i.val f (List.ofFn x))
    (fun i x => (fshift i.val).2.1 _)
  have pav (x : Raw m) : (∑ i : Fin n, μ i * shiftBy i.val f (List.ofFn x)) =
      marginal (averaged n hn f hf) m x := by
    simp only [μ, ← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range, marginal,mass,averaged,average_apply,div_eq_inv_mul]
  have sums : (∑ i : Fin n, μ i * mutualInfoBits d (1-d) (fun x : Raw m => shiftBy i.val f (List.ofFn x))) =
       (n:ℝ)⁻¹ * ∑ t ∈ range n, a t := by simp only [μ,a,info,← Finset.mul_sum,← Fin.sum_univ_eq_sum_range]
  simp only [pav,sums] at conc
  change (n:ℝ)⁻¹ * _ ≤ blockInfo d (averaged n hn f hf) m at conc
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  have mr : (0:ℝ)<m := by exact_mod_cast hm
  have cs : (∑ t ∈ range n, a t) ≤ n*blockInfo d (averaged n hn f hf) m := by
    simpa only [← mul_assoc,mul_inv_cancel₀ nr.ne',one_mul] using mul_le_mul_of_nonneg_left conc nr.le
  change info d f n / n ≤ _
  field_simp
  nlinarith

end
end BDC.Sliding
