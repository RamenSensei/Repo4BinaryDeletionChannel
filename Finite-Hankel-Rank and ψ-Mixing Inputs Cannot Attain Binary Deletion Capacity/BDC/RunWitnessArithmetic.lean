import BDC.RunWitnessCache

/-! Exact rational bounds for the six input labels. Every decision is reduced
by the kernel. The weaker decimal bounds in the three entropy certificates
leave a strict margin after rounding and truncation. -/
namespace BDC.RunWitnessData
open BDC.EntropyIntervals
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem single_floor : (31595/10000 : ℚ) ≤ single := by decide +kernel
theorem double_floor : (3751/1000 : ℚ) ≤ double := by
  have eq : double = qsum cutoff (fun k => hLower (RunWitnessCache.pairLower k) (RunWitnessCache.pairUpper k)) :=
    RunWitnessCache.qsum_congr _ _ fun k hk => congrArg₂ hLower
      (RunWitnessCache.pair_eq k hk).1 (RunWitnessCache.pair_eq k hk).2
  rw [eq]
  decide +kernel
theorem average_ceiling : averageUpper ≤ (234635/100000 : ℚ) := by decide +kernel

theorem probability_ceilings (k : ℕ) (hk : k<cutoff) :
    psHi k≤1 ∧ sumHi k≤1 ∧ ∀ i, poissonHi i k≤1 := by
  rw [(RunWitnessCache.positive_eq k hk).2,(RunWitnessCache.pair_eq k hk).2]
  exact RunWitnessCache.small k hk

theorem remaining_nonnegative (i : Fin 6) :
    0 ≤ slope i*u2+1-qsum cutoff (fun k => (k+1:ℚ)*poissonLo i k) := by
  have all : ∀ i : Fin 6, 0 ≤ slope i*u2+1-qsum cutoff (fun k => (k+1:ℚ)*poissonLo i k) := by
    decide +kernel
  exact all i

theorem arithmetic :
    (meanSlope*u2^2)/9 ≤ start*((1-join)*single+join*double)-averageUpper := by
  have small : meanSlope*u2^2/9 ≤
      start*((1-join)*(31595/10000)+join*(3751/1000))-(234635/100000) := by decide +kernel
  apply small.trans
  apply sub_le_sub _ average_ceiling
  apply mul_le_mul_of_nonneg_left _ start_nonneg
  exact add_le_add (mul_le_mul_of_nonneg_left single_floor (sub_nonneg.mpr join_bounds.2))
    (mul_le_mul_of_nonneg_left double_floor join_bounds.1)
end BDC.RunWitnessData
