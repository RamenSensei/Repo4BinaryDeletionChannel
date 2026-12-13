import BDC.MarkovInformation
import BDC.VisibleMarkov
import BDC.MarkovSmoothing
import BDC.RankApprox
import BDC.Attainment
import BDC.Consequences

/-! Increasing visible Markov order approximates deletion-channel capacity.
A block marginal is chosen after the positive stationary target is chosen. -/
namespace BDC.MarkovApprox
open BDC.Rate BDC.Cylinders BDC.Source BDC.MarkovInformation
open BDC.IndependentBlocks BDC.Information BDC.VisibleMarkov Filter
open scoped Topology
noncomputable section

/-- A fixed finite block suffices to transfer any strict lower bound on
the target rate to every stationary model matching that marginal and
dominating the target's raw entropy rate. -/
theorem finite_test {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {P : Family} (st : Stationary P) {R : ℝ} (hR : R<rate d P) :
    ∃ m : ℕ, 0<m ∧ ∀ Q : Family, Stationary Q → marginal Q m=marginal P m →
      rawRate P ≤ rawRate Q → R<rate d Q := by
  let penalty (n : ℕ) := ((1/2:ℝ)*(Real.log (n+1:ℝ)/n)+(Real.log 4+1)/n)/Real.log 2
  have pen : Tendsto penalty atTop (𝓝 0) := by
    have e := ((BDC.MeanScore.log_length_per_site.const_mul (1/2:ℝ)).add
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log 4+1))).div_const (Real.log 2)
    simpa only [zero_div,mul_zero,add_zero] using e
  have lim := (tendsto_const_nhds (x:=rawRate P)).sub
    (((rawEntropy_tends_rate P st).sub (blockInfo_tends_rate hd hd1 P st)).add pen)
  simp only [add_zero] at lim
  obtain ⟨m,hm,near⟩ := ((eventually_gt_atTop (0:ℕ)).and (lim.eventually_const_lt (by linarith : R<rawRate P-(rawRate P-rate d P)))).exists
  refine ⟨m,hm,fun Q hQ matchBlock entropyRate => ?_⟩
  have mp : (0:ℝ)<m := Nat.cast_pos.mpr hm
  have costLim : cost d (1-d) m / m ≤ penalty m := by
    have b := RunCapacity.cost_upper hd (sub_nonneg.mpr hd1) (show d+(1-d)=1 by ring) m
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    change cost d (1-d) m / m * Real.log 2 ≤ 1 / 2 * (Real.log (m+1:ℝ) / m) + (Real.log 4+1)/m
    field_simp [mp.ne'];nlinarith
  apply lt_of_lt_of_le _ (transfer hd hd1 hQ hm matchBlock.symm entropyRate)
  change R < rawRate P - ((rawEntropy P m / m - blockInfo d P m / m) + penalty m) at near
  rw [add_div,sub_div]
  linarith

/-- The order bound is uniform over all sufficiently long visible contexts
for the same positive target law. -/
theorem positive_source {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {P : Family}
    (st : Stationary P) (pos : ∀ w,0<mass P w) {R : ℝ} (hR : R<rate d P) :
    ∀ᶠ k : ℕ in atTop, R<rate d (source P k st pos) := by
  obtain ⟨m,_,above⟩ := finite_test hd hd1 st hR
  filter_upwards [eventually_ge_atTop m] with k hk
  let Q := source P k st pos
  have hQ := VisibleMarkov.stationary st pos k
  have ent : rawRate P≤rawRate Q := by
    apply le_of_tendsto_of_tendsto' (rawEntropy_tends_rate P st) (rawEntropy_tends_rate Q hQ)
    intro n;exact div_le_div_of_nonneg_right (entropy_max st pos k n) (Nat.cast_nonneg _)
  exact above Q hQ (marginal_eq st pos k m (by omega)) ent

theorem capacity_target {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {R : ℝ} (hR : R<capacity d) :
    ∃ (P : Family) (st : Stationary P) (pos : ∀ w,0<mass P w),
       ∀ᶠ k : ℕ in atTop, R<rate d (source P k st pos) := by
  obtain ⟨P,st,maximum⟩ := Attainment.stationary_maximizer hd hd1
  have limit : Tendsto (fun i => (1-MarkovSmoothing.theta i)*rate d P) atTop (𝓝 (capacity d)) := by
    rw [←maximum]
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub MarkovSmoothing.theta_zero).mul_const (rate d P)
  obtain ⟨i,hi⟩ := (limit.eventually_const_lt hR).exists
  have st' := MarkovSmoothing.stationary st i
  have pos' := MarkovSmoothing.positive P i
  exact ⟨_,st',pos',positive_source hd hd1 st' pos' (hi.trans_le (MarkovSmoothing.rate_lower hd hd1 st i))⟩

/-- The Markov-source approximation from the proof of Li–Tan, Corollary
3.3, specialized to binary deletions and combined with TIT Theorem 1. For every sufficiently large memory bound
there is a strictly suboptimal stationary, irreducible, aperiodic visible
Markov source above the requested target. -/
theorem eventual_visible {d : ℝ} (hd : 0<d) (hd1 : d<1) {R : ℝ} (hR : R<capacity d) :
    ∀ᶠ k : ℕ in atTop, ∃ Q : Family, PrimitiveMarkov k Q ∧ R<rate d Q ∧ rate d Q<capacity d := by
  obtain ⟨P,st,pos,all⟩ := capacity_target hd.le hd1.le hR
  filter_upwards [all] with k near
  let Q := source P k st pos
  have sq := VisibleMarkov.stationary st pos k
  obtain ⟨c,C,cp,_,bounds⟩ := comparison st pos k
  have ord : c ≤ C := by
    have e := bounds 0 le_rfl [] []
    simpa only [sq.1,mul_one] using e.1.trans e.2
  exact ⟨Q,realizes st pos k,near,Paper.product_nonattainment d hd hd1 Q sq ⟨0,c,C,cp,ord,bounds⟩⟩

/-- The two inequalities concern the operational capacity of the actual
unmarked channel. The order and visible Markov law can depend on epsilon. -/
theorem capacity_approximation {d : ℝ} (hd : 0<d) (hd1 : d<1) {ε : ℝ} (hε : 0<ε) :
    ∃ (k : ℕ) (Q : Family), 0<k ∧ PrimitiveMarkov k Q ∧
      Operational.operationalCapacity d-ε<rate d Q ∧ rate d Q<Operational.operationalCapacity d := by
  rw [Paper.operational_eq_capacity hd hd1]
  obtain ⟨k,hk,Q,mark,lo,hi⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (eventual_visible hd hd1 (show capacity d-ε<capacity d by linarith))).exists
  exact ⟨k,Q,hk,mark,lo,hi⟩

end
end BDC.MarkovApprox
