import BDC.PathResults
import BDC.ExteriorCoefficient

namespace BDC.PsiCoefficient
open BDC.PathResults BDC.TwoSided BDC.Exterior MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem eventually_below (μ : Measure Path) [IsProbabilityMeasure μ] (mx : Exterior.PsiMixing μ)
    {η : ℝ} (hη : 0<η) : ∃ g, coefficient μ g < ENNReal.ofReal η := by
  obtain ⟨g,b⟩ := mx (η/2) (half_pos hη)
  exact ⟨g,((coefficient_le μ g (half_pos hη).le).mpr b).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη))⟩

def firstBelow (μ : Measure Path) [IsProbabilityMeasure μ] (mx : Exterior.PsiMixing μ)
    {η : ℝ} (hη : 0<η) := Nat.find (eventually_below μ mx hη)

theorem firstBelow_spec (μ : Measure Path) [IsProbabilityMeasure μ] (mx : Exterior.PsiMixing μ)
    {η : ℝ} (hη : 0<η) : coefficient μ (firstBelow μ mx hη)<ENNReal.ofReal η :=
  Nat.find_spec (eventually_below μ mx hη)

theorem firstBelow_min (μ : Measure Path) [IsProbabilityMeasure μ] (mx : Exterior.PsiMixing μ)
    {η : ℝ} (hη : 0<η) (g : ℕ) (h : coefficient μ g<ENNReal.ofReal η) :
    firstBelow μ mx hη ≤ g := Nat.find_min' (eventually_below μ mx hη) h

/-- The literal strict-threshold formulation of TIT Corollary 2. -/
theorem diverges {d η : ℝ} (hd : 0<d) (hd1 : d<1) (hη : 0<η) (h1 : η<1)
    (μ : ℕ→ProbabilityMeasure Path) (st : ∀ i, MeasurePreserving shift (μ i) (μ i))
    (mx : ∀ i, Exterior.PsiMixing (μ i))
    (near : Tendsto (fun i=>Rate.rate d (law (μ i))) atTop (𝓝 (Operational.operationalCapacity d))) :
    Tendsto (fun i=>firstBelow (μ i) (mx i) hη) atTop atTop := by
  rw [Paper.operational_eq_capacity hd hd1] at near
  let m := fun i=>(Exterior.psi_iff (μ i) _ (all_marginals (μ i) (st i))).mpr (mx i)
  apply tendsto_atTop_mono _ (MixingGap.diverges hd hd1 hη h1 _ (fun i=>stationary _ (st i)) m near)
  intro i
  apply MixingGap.firstGap_min
  apply (Exterior.product_iff (μ i) _ (all_marginals _ (st i)) _ _ _).mpr
  exact (coefficient_le (μ i) _ hη.le).mp (firstBelow_spec (μ i) (mx i) hη).le
end
end BDC.PsiCoefficient
