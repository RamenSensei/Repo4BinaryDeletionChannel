import BDC.BlockCylinder
import BDC.RunCapacity
import BDC.MeanScore

/-! TIT VIII, the quantitative approximation by stationary finite-rank sources. -/
namespace BDC.RankApprox
open BDC.Channel BDC.Information BDC.Rate BDC.Subadditivity BDC.Source BDC.IndependentBlocks
open BDC.Cylinders (Stationary Family mass hankelMatrix)
open BDC.Claims BDC.BlockSource Filter Set
open scoped Topology
noncomputable section

def gap (d : ℝ) (s : ℕ) := capacity d - rankOptimum d s

theorem optimum_mono {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {s t : ℕ} (hs : 1≤s) (hst : s≤t) :
    rankOptimum d s ≤ rankOptimum d t := by
  obtain ⟨P,hP,hPr,e,_⟩ := rankOptimum_attained hd hd1 hs
  obtain ⟨_,_,_,et,ub⟩ := rankOptimum_attained hd hd1 (hs.trans hst)
  rw [e,et]; exact ub P hP (hPr.trans (by exact_mod_cast hst))

theorem nonnegative {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {s : ℕ} (hs : 1≤s) : 0≤gap d s := by
  obtain ⟨P,hP,_,e,_⟩ := rankOptimum_attained hd hd1 hs
  unfold gap;rw [e];exact sub_nonneg.mpr (rate_le_capacity hd hd1 P hP)

theorem positive_of_exclusion (excluded : FiniteRankNonattainment) {d : ℝ} (hd : 0<d) (hd1 : d<1) {s : ℕ} (hs : 1≤s) :
    0<gap d s := by
  obtain ⟨P,hP,hr,e,_⟩ := rankOptimum_attained hd.le hd1.le hs
  unfold gap;rw [e];exact sub_pos.mpr (excluded d hd hd1 P hP ⟨s,hr⟩)

theorem capacity_le_single {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (m : ℕ) (hm : 0<m) :
    capacity d ≤ blockCapacity d m / m := by
  let h := capacity_subadditive hd hd1
  have hb : BddBelow (range fun n : ℕ => blockCapacity d n / n) := by
    refine ⟨0,?_⟩;rintro _ ⟨n,rfl⟩
    obtain ⟨p,hp,_⟩ := block_optimum d n
    exact div_nonneg (hp ▸ mutualInfo_nonneg hd (sub_nonneg.mpr hd1) p.val p.property.1 p.property.2) (Nat.cast_nonneg _)
  have e := tendsto_nhds_unique (optimum_rate_tends_capacity hd hd1) (h.tendsto_lim hb)
  rw [e]; exact h.lim_le_div hb hm.ne'

/-- The nonstationary process starts at a true independent block boundary.
Shift averaging yields a stationary law of the same bounded Hankel rank. -/
theorem quantitative {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (m : ℕ) (hm : 0<m) :
    gap d (m*2^m) ≤ cost d (1-d) m / m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
  let m := n+1
  obtain ⟨p,ep,_⟩ := block_optimum d m
  let P := source p
  let s := m*2^m
  have hs : 1≤s := Nat.mul_pos hm (by positivity)
  have ns := BDC.Sliding.nonstationary_le_stationary hd hd1 s hs (fun _ => P)
    (fun _ => consistent p) (fun _ => rank_bound p)
  let F (t : ℕ) := blockInfo d P t/t
  have upper : IsBoundedUnder (·≤·) atTop F := by
    refine ⟨blockCapacity d 1,(eventually_gt_atTop 0).mono fun n hn => ?_⟩
    change blockInfo d P n / n ≤ _
    exact (div_le_iff₀ (by exact_mod_cast hn : 0<(n:ℝ))).mpr
      (by rw [mul_comm (blockCapacity d 1)];exact BDC.Sliding.linear_upper hd hd1 _ (consistent p) n)
  let b := blockCapacity d m-cost d (1-d) m
  have below : b/m ≤ limsup F atTop := by
    apply le_limsup_of_frequently_le _ upper
    rw [frequently_atTop]
    intro a
    let k := a+1
    have hk : 0<k := Nat.succ_pos a
    have kp : (0:ℝ)<k := by exact_mod_cast hk
    have mp : (0:ℝ)<m := by exact_mod_cast hm
    refine ⟨k*m,(Nat.le_succ a).trans (Nat.le_mul_of_pos_right _ hm),?_⟩
    change b/m ≤ blockInfo d P (k*m) / ((k*m:ℕ):ℝ)
    rw [Nat.cast_mul,le_div_iff₀ (mul_pos kp mp)]
    have bound := repeated_info hd hd1 p k
    change (k:ℝ)*(mutualInfoBits d (1-d) p.val-cost d (1-d) m) ≤ blockInfo d P (k*m) at bound
    rw [← ep] at bound
    calc b/m*((k:ℝ)*m) = k*b := by field_simp [mp.ne']
         _ ≤ _ := bound
  have h := below.trans ns
  have c := capacity_le_single hd hd1 m hm
  dsimp only [b] at h
  rw [sub_div] at h
  change capacity d-rankOptimum d s ≤ _
  linarith

/-- The positive-rank sequence is monotone decreasing, and its limit is zero. -/
theorem decreasing_to_zero {d : ℝ} (hd : 0≤d) (hd1 : d≤1) :
    AntitoneOn (gap d) (Set.Ici 1) ∧ Tendsto (gap d) atTop (𝓝 0) := by
  have anti : AntitoneOn (gap d) (Set.Ici 1) := by
    intro s hs t _ hst
    exact sub_le_sub_left (optimum_mono hd hd1 hs hst) _
  refine ⟨anti,?_⟩
  apply Metric.tendsto_nhds.mpr;intro ε hε
  have L := BDC.MeanScore.log_length_per_site.const_mul (1/2:ℝ)
  have K := tendsto_const_div_atTop_nhds_zero_nat (Real.log 4+1)
  have rateBound :=  (L.add K).div_const (Real.log 2)
  simp only [mul_zero,add_zero,zero_div] at rateBound
  obtain ⟨m,hm,hε'⟩ := ((eventually_gt_atTop (0:ℕ)).and (rateBound.eventually_lt_const hε)).exists
  have b := BDC.RunCapacity.cost_upper hd (sub_nonneg.mpr hd1) (show d+(1-d)=1 by ring) m
  have lg := Real.log_pos (by norm_num : (1:ℝ)<2)
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have small : cost d (1-d) m / m < ε := by
    refine lt_of_le_of_lt ?_ hε'
    apply (le_div_iff₀ lg).mpr
    change cost d (1-d) m / m * Real.log 2 ≤ 1 / 2 * (Real.log (m+1:ℝ) / m) + (Real.log 4+1)/m
    field_simp [mp.ne']; nlinarith
  let s := m*2^m
  have sp : 1≤s := Nat.mul_pos hm (by positivity)
  filter_upwards [eventually_ge_atTop s] with t ht
  have ht1 := sp.trans ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (nonnegative hd hd1 ht1)]
  exact (anti sp ht1 ht).trans_lt ((quantitative hd hd1 m hm).trans_lt small)

end
end BDC.RankApprox
