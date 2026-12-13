import BDC.RunConditionalWord
import BDC.RunMaskDistribution

/-! Entropy in the actual unmarked output of finitely many alternating
binary runs of iid bounded lengths, with no supplied locations for erased
or merged runs. Only seven boundary segments are lost. -/
namespace BDC.AlternatingEntropy
open BDC.AlternatingRuns BDC.RowSplit BDC.Subadditivity BDC.PositiveRunGroups BDC.RunMaskScore
open BDC.RunObservationEntropy Finset Filter
open scoped Classical Topology
noncomputable section

def yieldPerRun {B : ℕ} (z : Fin (B+1)→ℝ) : ℝ :=
  (1-z 0)^2*(1+(z 0)^2)*(H1 z+z 0*(1-z 0)*(1+(z 0)^2)*(H2 z-H1 z))

theorem finite_lower {B : ℕ} (z : Fin (B+1)→ℝ) (zn : ∀ i,0≤z i) (zt : ∑ i,z i=1) (q : z 0 < 1)
    (n : ℕ) : ((n-7:ℕ):ℝ)*yieldPerRun z ≤ entropy (push encoded (iid z n)) := by
  let p := positiveLaw z
  have pn : ∀ i,0≤p i := positiveLaw_nn z zn q
  have pt : ∑ i,p i=1 := positiveLaw_total z zt q
  have wn (b : Bool) : 0≤weight (z 0) b := by cases b <;> first | exact zn _ | exact (sub_pos.mpr q).le
  have wt : ∑ b,weight (z 0) b=1 := by simp [weight,Fintype.sum_bool]
  have nh : 0≤H1 z := by
    change 0 ≤ (∑ i,Real.negMulLog (p i))/Real.log 2
    apply div_nonneg _ (Real.log_nonneg (by norm_num))
    exact sum_nonneg fun i _=>Real.negMulLog_nonneg (pn i) ((single_le_sum (fun j (_:j∈univ) => pn j) (mem_univ i)).trans_eq pt)
  obtain ⟨one,two,mono⟩ := levels z zn zt q
  have twelve : H1 z ≤ H2 z := by rw [←one,←two];exact mono (by decide : 1≤2)
  have use := average_score n (z 0) (zn _) q.le (H1 z) (H2 z) nh twelve
  apply use.trans
  let T (xy : (Fin n→Bool) × (Fin n→Fin B)) := encoded (fun i => if xy.1 i then (xy.2 i).succ else 0)
  have low := conditioning (iid (weight (z 0)) n) (iid p n) T (nonneg _ wn n) (total _ wt n) (nonneg _ pn n)
  rw [←agrees_finite, BDC.RunMaskDistribution.model z zn zt q]
  apply le_trans _ low
  exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (BDC.RunConditionalWord.lower z zn zt q m) (nonneg _ wn n m)

/-- The normalized entropy is eventually above every strict lower bound on
the stated per-segment yield, under the same bounded count law. -/
theorem asymptotic {B : ℕ} (z : Fin (B+1)→ℝ) (zn : ∀ i,0≤z i) (zt : ∑ i,z i=1) (q : z 0 < 1)
    {R : ℝ} (r : R<yieldPerRun z) : ∀ᶠ n : ℕ in atTop,
      R ≤ entropy (push encoded (iid z n))/n := by
  have t := tendsto_const_div_atTop_nhds_zero_nat (7*yieldPerRun z)
  filter_upwards [t.eventually_lt_const (sub_pos.mpr r),eventually_ge_atTop (7:ℕ)] with n near hn
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_lt_iff₀ np] at near
  have lo := finite_lower z zn zt q n
  rw [Nat.cast_sub hn] at lo
  apply (le_div_iff₀ np).mpr
  norm_num at lo
  nlinarith only [lo,near]

end
end BDC.AlternatingEntropy
