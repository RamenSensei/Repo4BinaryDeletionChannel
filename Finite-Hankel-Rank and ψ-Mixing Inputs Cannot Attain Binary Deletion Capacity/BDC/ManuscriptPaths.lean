import BDC.PathResults
import BDC.ExteriorCoefficient
import BDC.BradleyBinary
import BDC.MeasureAverage
import BDC.PsiCoefficient

/-! Reader-facing principal statements on genuine process laws. -/
namespace BDC.ManuscriptPaths

open BDC.Cylinders BDC.Source BDC.Rate BDC.TwoSided BDC.PathResults MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- A stationary cylinder family is the word law of a stationary
probability on the integer-indexed path space. -/
theorem realizes (P : Family) (hP : Stationary P) :
    ∃ μ : ProbabilityMeasure Path, MeasurePreserving shift μ μ ∧ law μ=P := by
  obtain ⟨ν,hν⟩ := PathLaw.exists_path_law P hP
  obtain ⟨μ,ray_law,pres⟩ := extend ν (PathLaw.measurePreserving_shift P hP ν hν)
  refine ⟨μ,pres,law_of_matches μ P ?_⟩
  intro s n a
  rw [atom,←map_measureReal_apply (continuous_ray _).measurable (PathLaw.clopen_atom _).isOpen.measurableSet,
    ray_law,hν]

/-- TIT Theorem 1 and its compatible-grid extension, at operational capacity. -/
theorem tit_one {d : ℝ} (hd : 0<d) (hd1 : d<1) (μ : ProbabilityMeasure Path)
    (pres : MeasurePreserving shift μ μ)
    (comparison : (∃ (g : ℕ) (c C : ℝ), 0<c ∧ c≤C ∧ Exterior.EventBounds μ g c C) ∨
      Claims.CyclicComparison (law μ)) : rate d (law μ)<Operational.operationalCapacity d := by
  rw [Paper.operational_eq_capacity hd hd1]
  rcases comparison with ⟨g,c,C,hc,hC,h⟩ | phases
  · exact Paper.product_nonattainment d hd hd1 _ (stationary μ pres)
      ⟨g,c,C,hc,hC,(Exterior.product_iff μ _ (all_marginals μ pres) g c C).mpr h⟩
  · exact Paper.cyclic_nonattainment d hd hd1 _ (stationary μ pres) phases

/-- ISIT Theorem 1. Its third clause is an attained maximum over
integer-indexed stationary laws with the actual real infinite word matrix. -/
theorem isit_one {d : ℝ} (hd : 0<d) (hd1 : d<1) :
    (∀ μ : ProbabilityMeasure Path, MeasurePreserving shift μ μ →
      (∃ s : ℕ, (matrix μ).cRank ≤ s) → rate d (law μ)<Operational.operationalCapacity d) ∧
    (∀ μ : ProbabilityMeasure Path, MeasurePreserving shift μ μ →
      Tendsto (Exterior.coefficient μ) atTop (𝓝 0) → rate d (law μ)<Operational.operationalCapacity d) ∧
    ∀ s : ℕ, 1≤s → ∃ μ : ProbabilityMeasure Path, MeasurePreserving shift μ μ ∧ (matrix μ).cRank≤s ∧
      rate d (law μ)<Operational.operationalCapacity d ∧
      ∀ ν : ProbabilityMeasure Path, MeasurePreserving shift ν ν → (matrix ν).cRank≤s →
        rate d (law ν) ≤ rate d (law μ) := by
  refine ⟨finite_rank_gap hd hd1,fun μ h m => psi_gap hd hd1 μ h ((Exterior.coefficient_tends_zero_iff μ).mp m),?_⟩
  intro s hs
  obtain ⟨P,st,rank,_,best⟩ := Claims.rankOptimum_attained hd.le hd1.le hs
  obtain ⟨μ,p,eq⟩ := realizes P st
  have r : (matrix μ).cRank≤s := by rwa [matrix_eq,eq]
  refine ⟨μ,p,r,finite_rank_gap hd hd1 μ p ⟨s,r⟩,?_⟩
  intro ν h hr
  rw [eq]
  rw [matrix_eq] at hr
  exact best _ (stationary ν h) hr

/-- Both common-gap conclusions of TIT Corollary 2 in the full σ-algebras. -/
theorem tit_corollary_two {d : ℝ} (hd : 0<d) (hd1 : d<1) :
    (∀ (g : ℕ) (c C : ℝ), 0<c → c≤C → ∃ κ : ℝ, 0<κ ∧ ∀ μ : ProbabilityMeasure Path,
      MeasurePreserving shift μ μ → Exterior.EventBounds μ g c C →
      rate d (law μ) ≤ Operational.operationalCapacity d-κ) ∧
    ∀ (η : ℝ) (hη : 0<η), η<1 → ∀ (μ : ℕ → ProbabilityMeasure Path)
      (st : ∀ i, MeasurePreserving shift (μ i) (μ i)) (mx : ∀ i, Exterior.PsiMixing (μ i)),
      Tendsto (fun i => rate d (law (μ i))) atTop (𝓝 (Operational.operationalCapacity d)) →
      Tendsto (fun i => PsiCoefficient.firstBelow (μ i) (mx i) hη) atTop atTop := by
  constructor
  · intro g c C hc hC
    obtain ⟨κ,hκ,b⟩ := Paper.common_product_gap d hd hd1 g c C hc hC
    refine ⟨κ,hκ,?_⟩
    intro μ st h
    rw [Paper.operational_eq_capacity hd hd1]
    exact b (law μ) (stationary μ st) ((Exterior.product_iff μ _ (all_marginals μ st) g c C).mpr h)
  · intro η hη h1 μ st mx near
    exact PsiCoefficient.diverges hd hd1 hη h1 μ st mx near

/-- A nonempty stationary class with fixed exterior product bounds attains its
maximum information rate strictly below operational capacity. -/
theorem tit_corollary_two_attained {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (g : ℕ) {c C : ℝ} (hc : 0 < c) (hC : c ≤ C)
    (hne : ∃ μ : ProbabilityMeasure Path,
      MeasurePreserving shift μ μ ∧ Exterior.EventBounds μ g c C) :
    ∃ μ : ProbabilityMeasure Path, MeasurePreserving shift μ μ ∧
      Exterior.EventBounds μ g c C ∧ rate d (law μ) < Operational.operationalCapacity d ∧
      ∀ ν : ProbabilityMeasure Path, MeasurePreserving shift ν ν →
        Exterior.EventBounds ν g c C → rate d (law ν) ≤ rate d (law μ) := by
  let S := {P : Family | Stationary P ∧ ProductBounds P g c C}
  have word (w : Word) : Continuous (fun P => mass P w) :=
    continuous_subtype_val.comp (continuous_apply w)
  have joined (j : ℕ) (u v : Word) : Continuous (fun P => joint P j u v) :=
    continuous_finsetSum _ fun z _ => word (u ++ List.ofFn z ++ v)
  have closedBounds : IsClosed {P : Family | ProductBounds P g c C} := by
    simp only [ProductBounds, ofPred_forall, ofPred_and]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun u =>
      isClosed_iInter fun v =>
        (isClosed_le ((continuous_const.mul (word u)).mul (word v)) (joined j u v)).inter
        (isClosed_le (joined j u v) ((continuous_const.mul (word u)).mul (word v)))
  have compact : IsCompact S := (stationary_closed.inter closedBounds).isCompact
  obtain ⟨μ₀,st₀,b₀⟩ := hne
  have asWords (ν : ProbabilityMeasure Path) (st : MeasurePreserving shift ν ν) :
      ProductBounds (law ν) g c C ↔ Exterior.EventBounds ν g c C :=
    Exterior.product_iff ν (law ν) (all_marginals ν st) g c C
  have nonempty : S.Nonempty := ⟨law μ₀, stationary μ₀ st₀, (asWords μ₀ st₀).mpr b₀⟩
  have usc : UpperSemicontinuousOn (rate d) S :=
    (rate_usc hd.le hd1.le).mono fun _ h => h.1
  obtain ⟨P,hP,hmax⟩ := usc.exists_isMaxOn nonempty compact
  obtain ⟨μ,st,e⟩ := realizes P hP.1
  have bound : Exterior.EventBounds μ g c C := (asWords μ st).mp (e ▸ hP.2)
  refine ⟨μ,st,bound,tit_one hd hd1 μ st (Or.inl ⟨g,c,C,hc,hC,bound⟩),?_⟩
  intro ν stν boundsν
  rw [e]
  exact isMaxOn_iff.mp hmax (law ν) ⟨stationary ν stν, (asWords ν stν).mpr boundsν⟩

end
end BDC.ManuscriptPaths
