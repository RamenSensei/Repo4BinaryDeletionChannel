import BDC.CyclicFinal
import BDC.FiniteRankBridge
import BDC.Nonstationary
import BDC.Unphased
import BDC.RunCapacity
import BDC.RestrictedMax

namespace BDC.Paper

/-- TIT Theorem 1, ordinary stationary product-comparison case. -/
theorem product_nonattainment : Claims.ProductNonattainment := by
  rintro d hd hd1 P st ⟨g,c,C,hc,hcC,bounds⟩
  exact CyclicFinal.strict_of_system hd hd1
    (LemmaFour.singlePhase P st g hc (hc.trans_le hcC) bounds) st

/-- TIT Corollary 1. -/
theorem psi_nonattainment : Claims.PsiNonattainment :=
  Claims.psi_of_product product_nonattainment

/-- TIT Corollary 2, uniformity at one specified raw gap with common constants. -/
theorem common_product_gap : Claims.CommonProductGap :=
  Claims.commonGap_of_product product_nonattainment

/-- TIT Theorem 1, aligned finite cyclic phase extension. -/
theorem cyclic_nonattainment : Claims.CyclicNonattainment := CyclicFinal.cyclic_nonattainment

/-- TIT Theorem 2, all stationary binary sources of finite real word Hankel rank. -/
theorem finite_rank_nonattainment : Claims.FiniteRankNonattainment :=
  FiniteRankBridge.finite_rank_of_cyclic cyclic_nonattainment

theorem uniform_rank_gap : Claims.UniformRankGap :=
  Claims.uniform_of_pointwise finite_rank_nonattainment

theorem maximizers_infinite_rank : Claims.MaximizersInfiniteRank :=
  Claims.infinite_of_pointwise finite_rank_nonattainment

/-- TIT Theorem 3, consistent one-sided laws varying with block length. -/
theorem nonstationary_gap : Claims.NonstationaryGap :=
  Sliding.nonstationary_of_pointwise finite_rank_nonattainment

end BDC.Paper
