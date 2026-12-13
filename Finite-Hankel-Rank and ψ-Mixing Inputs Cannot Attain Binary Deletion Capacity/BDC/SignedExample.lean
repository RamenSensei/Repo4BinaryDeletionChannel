import BDC.BinaryClockRank
import BDC.BinaryClockReadout
import BDC.HiddenSupport
import BDC.ManuscriptPaths

namespace BDC.SignedExample
open BDC.Cylinders BDC.HiddenMarkov BDC.TwoSided BDC.PathResults MeasureTheory Matrix
noncomputable section

/-- A stationary binary source has finite real word Hankel rank at most
128 and admits no nonnegative finite-dimensional linear realization,
even with a free nonnegative terminal column. -/
theorem exists_general :
    ∃ μ : ProbabilityMeasure Path, MeasurePreserving shift μ μ ∧ (matrix μ).cRank ≤ (128 : ℕ) ∧
      ∀ (s : ℕ) (start β : Fin s → ℝ) (A : Bool → Matrix (Fin s) (Fin s) ℝ),
        (∀ i, 0 ≤ start i) → (∀ i, 0 ≤ β i) → (∀ b i j, 0 ≤ A b i j) →
        ¬(∀ w, mass (law μ) w = dotProduct start ((matrixWord A w).mulVec β)) := by
  obtain ⟨P,st,encoded⟩ := BinaryClock.stationary_source GramExample.prob GramExample.nonneg
    GramExample.empty GramExample.sum_left GramExample.sum_right
  obtain ⟨α,γ,M,repr⟩ := GramExample.finite_representation
  have rank := BinaryClockRank.bound _ α γ M repr P encoded
  obtain ⟨μ,pres,lawEq⟩ := ManuscriptPaths.realizes P st
  refine ⟨μ,pres,by rwa [matrix_eq,lawEq],?_⟩
  intro s start β A hs hβ ha model
  rw [lawEq] at model
  apply HiddenSupport.no_nonnegative_terminal P (fun m => (GramExample.prefix m).flatMap BinaryClock.code)
    (fun n => (GramExample.suffix n).flatMap BinaryClock.code) _ start β A hs hβ ha model
  intro m n
  rw [encoded]
  exact BinaryClockReadout.gram_zero_iff m n

/-- A stationary binary source has finite real word Hankel rank, yet no finite
nonnegative hidden-state representation, even without stochastic constraints
on the nonnegative matrices. -/
theorem exists_process :
    ∃ μ : ProbabilityMeasure Path, MeasurePreserving shift μ μ ∧ (matrix μ).cRank ≤ (128:ℕ) ∧
      ∀ (s : ℕ) (start : Fin s → ℝ) (A : Bool → Matrix (Fin s) (Fin s) ℝ),
        (∀ i,0≤start i) → (∀ b i j,0≤A b i j) →
        ¬(∀ w,mass (law μ) w = dotProduct start ((matrixWord A w).mulVec (fun _=>1))) := by
  obtain ⟨μ, st, rk, no⟩ := exists_general
  exact ⟨μ, st, rk, fun s start A hs ha =>
    no s start (fun _ => 1) A hs (fun _ => zero_le_one) ha⟩

end
end BDC.SignedExample
