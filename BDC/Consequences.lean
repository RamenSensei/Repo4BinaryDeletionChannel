import BDC.Paper
import BDC.MixingGap
import BDC.PhaseEstimator
import BDC.TotalErgodic
import BDC.RankApprox
import BDC.Attainment
import BDC.ErgodicMaximum
import BDC.Converse
import BDC.Achievability

namespace BDC.Paper
open BDC.Rate BDC.Cylinders BDC.PathLaw MeasureTheory

theorem operational_eq_capacity {d : ℝ} (hd : 0<d) (hd1 : d<1) :
    Operational.operationalCapacity d = capacity d :=
  Operational.operational_eq_of_achievable hd.le hd1.le (Achievability.capacity_achievable hd hd1)

theorem ergodic_maximizer {d : ℝ} (hd : 0≤d) (hd1 : d≤1) :
    ∃ (P : Family) (μ : ProbabilityMeasure Path), Stationary P ∧ rate d P = capacity d ∧
      (∀ n, Matches P n μ) ∧ Ergodic shift μ :=
  ErgodicMaximum.exists_ergodic hd hd1 (Attainment.stationary_maximizer hd hd1)

theorem rank_gap_pos {d : ℝ} (hd : 0<d) (hd1 : d<1) {s : ℕ} (hs : 1≤s) :
    0 < RankApprox.gap d s := RankApprox.positive_of_exclusion finite_rank_nonattainment hd hd1 hs

end BDC.Paper
