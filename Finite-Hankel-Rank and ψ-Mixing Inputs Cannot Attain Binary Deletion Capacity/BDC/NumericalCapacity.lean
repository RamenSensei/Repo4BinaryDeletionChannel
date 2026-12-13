import BDC.PoissonRunBridge
import BDC.AlternatingEntropy
import BDC.RunWitnessReal
import BDC.RunWitnessArithmetic
import BDC.EndpointCodes

/-! TIT p. 10. A direct lower bound for the operational capacity of the
ordinary, unmarked binary deletion channel, including both endpoints. -/
namespace BDC.NumericalCapacity
open BDC.Rate BDC.RunWitnessReal BDC.RunWitnessData BDC.PoissonRunBridge

private theorem finite_outputs : RunBound :=
  fun _ _ z zn zt _ q n => AlternatingEntropy.finite_lower z zn zt q n

/-- The factor 1/9 follows from an explicit six-point distribution of raw
alternating run parameters and rigorous bounds for all discarded tails. -/
theorem one_ninth {d : ℝ} (hd : 0≤d) (hd1 : d≤1) :
    (1-d)/9 ≤ capacity d := by
  rcases hd1.lt_or_eq with h|rfl
  · have cert := certified ⟨probability_ceilings,remaining_nonnegative,arithmetic⟩
    have cap := from_counts finite_outputs cutoff w lam weight_nn weight_total_real lam_pos hd h
    have both := cert.trans cap
    have r := sub_pos.mpr h
    have prod := (le_div_iff₀ r).mp both
    apply (le_of_mul_le_mul_right _ mean_pos : (1-d)/9≤capacity d)
    linarith only [prod]
  · simp [BDC.Endpoints.delete_all_capacity]

theorem operational {d : ℝ} (hd : 0≤d) (hd1 : d≤1) :
    (1-d)/9 ≤ Operational.operationalCapacity d := by
  rw [Operational.all_parameters hd hd1]
  exact one_ninth hd hd1

end BDC.NumericalCapacity
