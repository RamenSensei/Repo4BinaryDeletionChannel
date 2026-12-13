import BDC.Exterior
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

namespace BDC.Exterior
open BDC.Cylinders BDC.Information BDC.Source BDC.TwoSided BDC.ExteriorAtoms MeasureTheory Set
open scoped ENNReal
noncomputable section

/-- The eventwise version of a two-sided bound on a conditional probability
gives the pointwise almost-sure bounds for the conditional expectation. -/
theorem conditional_of_events {Ω : Type*} [M : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (m : MeasurableSpace Ω) (hm : m≤M) (W : Set Ω) (hW : MeasurableSet[M] W) (l u : ℝ)
    (bounds : ∀ E : Set Ω, MeasurableSet[m] E → l*μ.real E≤μ.real (E∩W) ∧ μ.real (E∩W)≤u*μ.real E) :
    ∀ᵐ x ∂μ, l ≤ (μ[W.indicator (fun _ => (1:ℝ)) | m]) x ∧
      (μ[W.indicator (fun _ => (1:ℝ)) | m]) x ≤ u := by
  let F := W.indicator (fun _ : Ω => (1:ℝ))
  let G := μ[F | m]
  have intF : Integrable F μ := (integrable_const _).indicator hW
  have intG : Integrable G (μ.trim hm) := integrable_condExp.trim hm stronglyMeasurable_condExp
  have joint (E : Set Ω) (hmE : MeasurableSet[m] E) : ∫ x in E, G x ∂μ.trim hm = μ.real (E∩W) := by
    rw [←setIntegral_trim hm (show StronglyMeasurable[m] G from stronglyMeasurable_condExp) hmE,
      setIntegral_condExp hm intF hmE]
    dsimp only [F]
    rw [setIntegral_indicator hW]
    simp
  have mass_const (E : Set Ω) (hmE : MeasurableSet[m] E) (a : ℝ) :
      ∫ _ in E, a ∂μ.trim hm = a*μ.real E := by
    rw [←setIntegral_trim hm stronglyMeasurable_const hmE,setIntegral_const,smul_eq_mul,mul_comm]
  apply ae_of_ae_trim hm
  have low : (fun _ : Ω => l) ≤ᵐ[μ.trim hm] G := by
    apply ae_le_of_forall_setIntegral_le (integrable_const _) intG
    intro E hE _
    rw [mass_const E hE,joint E hE]; exact (bounds E hE).1
  have high : G ≤ᵐ[μ.trim hm] (fun _ : Ω => u) := by
    apply ae_le_of_forall_setIntegral_le intG (integrable_const _)
    intro E hE _
    rw [mass_const E hE,joint E hE];exact (bounds E hE).2
  exact low.and high

theorem core_conditional (μ : Measure Path) [IsProbabilityMeasure μ] (P : Family)
    (mat : ∀ s n (a : Raw n), μ.real (TwoSided.atom s a)=marginal P n a)
    {g i j : ℕ} {c C : ℝ} (hc : 0<c) (hC : 0<C) (h : ProductBounds P g c C)
    (hi : g ≤ i) (hj : g ≤ j) (s : ℤ) (w : Word) :
    let m := observed (outside s (s+i+w.length+j))
    let W := (word (s+i) w).indicator (fun _ => (1:ℝ))
    ∀ᵐ x ∂μ, c^2/C*mass P w ≤ μ[W | m] x ∧ μ[W | m] x ≤ C^2/c*mass P w :=
  conditional_of_events μ _ (measurable_outside ..).comap_le _ (measurable_word ..) _ _
    (core_event μ P mat hc hC h hi hj s w)

end
end BDC.Exterior
