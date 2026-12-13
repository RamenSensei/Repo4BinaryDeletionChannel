import BDC.ExteriorGeneral
import BDC.ExteriorCoordinates

/-! The conventional supremum definition allows the mixing coefficient to
be infinite at a finite gap. Both event sigma-algebras use all integer
coordinates on their respective sides. -/
namespace BDC.Exterior
open BDC.Cylinders BDC.Information BDC.Source BDC.TwoSided MeasureTheory Set Topology Filter
open scoped ENNReal
noncomputable section

def coefficient (μ : Measure Path) (g : ℕ) : ℝ≥0∞ :=
  sSup {v | ∃ (s : ℤ) (j : ℕ), g ≤ j ∧ ∃ (A B : Set Path),
    MeasurableSet[cylinderEvents (X:=fun _ : ℤ=>Bool) (Iio s)] A ∧
    MeasurableSet[cylinderEvents (X:=fun _ : ℤ=>Bool) (Ici (s+j))] B ∧
    0<μ.real A ∧ 0<μ.real B ∧ v=ENNReal.ofReal |μ.real (A∩B)/(μ.real A*μ.real B)-1|}

theorem coefficient_le (μ : Measure Path) [IsProbabilityMeasure μ] (g : ℕ) {η : ℝ} (hη : 0≤η) :
    coefficient μ g ≤ ENNReal.ofReal η ↔ EventBounds μ g (1-η) (1+η) := by
  rw [coefficient,sSup_le_iff,ratio_iff]
  constructor
  · intro h s j hj A B hA hB ap bp
    exact (ENNReal.ofReal_le_ofReal_iff hη).mp (h _ ⟨s,j,hj,A,B,
      (congrArg (fun m => MeasurableSet[m] A) (past_coordinates s)).mp hA,
      (congrArg (fun m => MeasurableSet[m] B) (future_coordinates (s+j))).mp hB,ap,bp,rfl⟩)
  · rintro h _ ⟨s,j,hj,A,B,hA,hB,ap,bp,rfl⟩
    exact ENNReal.ofReal_le_ofReal (h s j hj A B
      ((congrArg (fun m => MeasurableSet[m] A) (past_coordinates s)).mpr hA)
      ((congrArg (fun m => MeasurableSet[m] B) (future_coordinates (s+j))).mpr hB) ap bp)

theorem coefficient_tends_zero_iff (μ : Measure Path) [IsProbabilityMeasure μ] :
    Tendsto (coefficient μ) atTop (𝓝 0) ↔ PsiMixing μ := by
  rw [ENNReal.tendsto_nhds_zero]
  constructor
  · intro h η hη
    obtain ⟨g,b⟩ := (h (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)).exists
    exact ⟨g,(coefficient_le μ g hη.le).mp b⟩
  · intro h η hη
    by_cases top : η=⊤
    · simp [top]
    have pos := ENNReal.toReal_pos hη.ne' top
    obtain ⟨g,b⟩ := h η.toReal pos
    filter_upwards [eventually_ge_atTop g] with n hn
    rw [←ENNReal.ofReal_toReal top,coefficient_le μ n pos.le]
    exact fun s j hj => b s j (hn.trans hj)

theorem raw_iff_coefficient (μ : Measure Path) [IsProbabilityMeasure μ] (P : Family)
    (mat : ∀ s n (a : Raw n), μ.real (TwoSided.atom s a)=marginal P n a) :
    Source.PsiMixing P ↔ Tendsto (coefficient μ) atTop (𝓝 0) :=
  (psi_iff μ P mat).trans (coefficient_tends_zero_iff μ).symm

end
end BDC.Exterior
