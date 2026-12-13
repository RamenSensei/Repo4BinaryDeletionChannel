import BDC
/-! Full-paper acceptance requires closed proofs of the named claims.
A successful library build is an independent, narrower check. -/
namespace BDC.Acceptance
example : Claims.ProductNonattainment := Paper.product_nonattainment
example : Claims.CyclicNonattainment := Paper.cyclic_nonattainment
example : Claims.PsiNonattainment := Paper.psi_nonattainment
example : Claims.FiniteRankNonattainment := Paper.finite_rank_nonattainment
example : Claims.UniformRankGap := Paper.uniform_rank_gap
example : Claims.MaximizersInfiniteRank := Paper.maximizers_infinite_rank
example : Claims.NonstationaryGap := Paper.nonstationary_gap
example : Claims.CommonProductGap := Paper.common_product_gap
end BDC.Acceptance
