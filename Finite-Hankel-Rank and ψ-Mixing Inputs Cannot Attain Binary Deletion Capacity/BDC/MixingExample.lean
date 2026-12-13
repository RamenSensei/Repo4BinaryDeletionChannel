import BDC.OneDependentExample
import BDC.RunRank
import BDC.ManuscriptPaths

namespace BDC.MixingExample
open BDC.TwoSided BDC.PathResults BDC.OneDependentExample MeasureTheory
noncomputable section

/-- A stationary binary path law with exact separated independence at gap
one and infinite real word Hankel rank, as asserted in the TIT introduction. -/
theorem exists_process :
    ∃ μ : ProbabilityMeasure Path, MeasurePreserving shift μ μ ∧
      Exterior.EventBounds μ 1 1 1 ∧ Exterior.PsiMixing μ ∧
      ∀ s : ℕ, (s:Cardinal)<(matrix μ).cRank := by
  obtain ⟨μ,pres,lawEq⟩ := ManuscriptPaths.realizes source OneDependentExample.stationary
  have cmp := independent
  rw [←lawEq] at cmp
  have events := (Exterior.product_iff μ _ (all_marginals μ pres) 1 1 1).mp cmp
  refine ⟨μ,pres,events,BradleyBinary.one_gap μ pres 1 (by norm_num) le_rfl events,?_⟩
  rw [matrix_eq,lawEq]
  exact RunRank.rank_of_ratio source true runs_positive run_ratio

end
end BDC.MixingExample
