import BDC.MarkovApprox
import BDC.MarkovExponential
import BDC.ManuscriptPaths

/-! TIT VIII, visible primitive finite-order Markov approximation on the
original two-sided path, with full past/future exponential relative bounds. -/
namespace BDC.MarkovPaths
open BDC.PathResults BDC.TwoSided BDC.VisibleMarkov BDC.Cylinders MeasureTheory

theorem events (μ : ProbabilityMeasure Path) (st : MeasurePreserving shift μ μ)
    {k : ℕ} (h : PrimitiveMarkov k (law μ)) :
    ∃ K ρ : ℝ, 0<K ∧ 0<ρ ∧ ρ<1 ∧
      ∀ j : ℕ, Exterior.EventBounds μ j (1-K*ρ^j) (1+K*ρ^j) := by
  obtain ⟨K,ρ,kp,rp,ru,mx⟩ := MarkovExponential.words h
  refine ⟨K,ρ,kp,rp,ru,fun j => (Exterior.product_iff μ _ (all_marginals μ st) ..).mp ?_⟩
  intro t ht u v
  obtain ⟨low,high⟩ := abs_le.mp (mx t u v)
  have reduce : K*ρ^t*mass (law μ) u*mass (law μ) v ≤ K*ρ^j*mass (law μ) u*mass (law μ) v :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one rp.le ru.le ht) kp.le)
      ((law μ u).property.1)) ((law μ v).property.1)
  constructor <;> nlinarith only [reduce,low,high]

theorem near_capacity {d ε : ℝ} (hd : 0<d) (hd1 : d<1) (he : 0<ε) :
    ∃ (k : ℕ) (μ : ProbabilityMeasure Path), 0<k ∧ MeasurePreserving shift μ μ ∧
      PrimitiveMarkov k (law μ) ∧
      Operational.operationalCapacity d-ε<Rate.rate d (law μ) ∧
      Rate.rate d (law μ)<Operational.operationalCapacity d ∧
      ∃ K ρ : ℝ, 0<K ∧ 0<ρ ∧ ρ<1 ∧ ∀ j : ℕ, Exterior.EventBounds μ j (1-K*ρ^j) (1+K*ρ^j) := by
  obtain ⟨k,Q,hk,m,lo,hi⟩ := MarkovApprox.capacity_approximation hd hd1 he
  obtain ⟨μ,st,e⟩ := ManuscriptPaths.realizes Q m.1
  have pm : PrimitiveMarkov k (law μ) := e ▸ m
  exact ⟨k,μ,hk,st,pm,e ▸ lo,e ▸ hi,events μ st pm⟩

end BDC.MarkovPaths
