import BDC.Paper
import BDC.RankApprox
import BDC.Attainment

/-! Consequences of strictness and approximation, with quantifiers exposed. -/
namespace BDC.QuantifierChecks
open BDC BDC.Cylinders BDC.Source BDC.Rate Filter

/-- Two bounds at possibly different thresholds already contradict maximality. -/
theorem incompatible {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (P : Family) (st : Stationary P) (hit : rate d P = capacity d)
    (g₁ g₂ : ℕ) (c C : ℝ) (hc : 0 < c)
    (lo : ∀ j ≥ g₁, ∀ u v, c * mass P u * mass P v ≤ joint P j u v)
    (hi : ∀ j ≥ g₂, ∀ u v, joint P j u v ≤ C * mass P u * mass P v) : False := by
  apply (Paper.product_nonattainment d hd hd1 P st ?_).ne hit
  refine ⟨max g₁ g₂,c,max c C,hc,le_max_left _ _,?_⟩
  intro j hj u v
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hj
  refine ⟨lo j h₁ u v,(hi j h₂ u v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (P u).property.1) (P v).property.1

/-- An actual maximizer exists, and violates at least one of the
two types of uniform bound at every finite threshold. -/
theorem witnesses {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ∃ P : Family, Stationary P ∧ rate d P = capacity d ∧
     ((∀ g : ℕ, ∀ c : ℝ, 0<c → ∃ j ≥ g, ∃ u v, joint P j u v < c * mass P u * mass P v) ∨
      (∀ g : ℕ, ∀ C : ℝ, ∃ j ≥ g, ∃ u v, C * mass P u * mass P v < joint P j u v)) := by
  obtain ⟨P,st,hit⟩ := BDC.Attainment.stationary_maximizer hd.le hd1.le
  refine ⟨P,st,hit,?_⟩
  by_contra! h
  obtain ⟨⟨g₁,c,hc,lo⟩,g₂,C,hi⟩ := h
  exact incompatible hd hd1 P st hit g₁ g₂ c C hc lo hi

/-- Swapping the quantifiers κ and s really is false, even at one fixed d. -/
theorem no_common_rank_gap {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ¬ ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℕ, 1 ≤ s → ∀ P : Family, Stationary P →
        (hankelMatrix P).cRank ≤ s → rate d P ≤ capacity d - κ := by
  rintro ⟨κ,hκ,b⟩
  have lim := (BDC.RankApprox.decreasing_to_zero hd.le hd1.le).2
  obtain ⟨s,hs,small⟩ := ((eventually_ge_atTop (1:ℕ)).and (lim.eventually_lt_const hκ)).exists
  obtain ⟨P,st,rk,eq,_⟩ := BDC.Claims.rankOptimum_attained hd.le hd1.le hs
  rw [BDC.RankApprox.gap,eq] at small
  linarith only [small,b s hs P st rk]

end BDC.QuantifierChecks
