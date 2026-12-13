import BDC

/- Explicit specifications for the added bridges, independent of the existing
   abbreviations for the main results. All witnesses come from the BDC library. -/
namespace BDC.RevisionGate
open BDC.Cylinders BDC.PeriodicRow BDC.AntiConcentration BDC.OrbitBridge

example (V : Orbit) :
    Stationary (uniformOrbit V) ∧
    (∀ y : Word, mass (uniformOrbit V) y =
      (∑ s ∈ Finset.range V.h, if PeriodicRow.raw V s y.length = y then (1:ℝ) else 0) / V.h) ∧
    (∀ d : ℝ, 0 ≤ d → d < 1 → ∀ y : Word,
      Thinning.retained d (uniformOrbit V) y = orbitTrace V d y) :=
  ⟨OrbitBridge.stationary V, OrbitBridge.uniform_mass V,
    fun _ hd h1 => OrbitBridge.retained_orbit V hd h1⟩

example (V : Orbit) {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (s n : ℕ) (hs : s < V.h) (y : Word) :
    Channel.row d (1-d) (PeriodicRow.raw V s n) y ≤
      ((V.h : ℝ)*(1-d^V.h) / ((1-d)*Real.sqrt (min (d^V.h) (1-d^V.h)))) *
      Thinning.retained d (uniformOrbit V) y / Real.sqrt (y.length+1 : ℝ) :=
  OrbitBridge.retained_atom V hd hd1 s n hs y

open BDC.HiddenMarkov BDC.TwoSided BDC.PathResults MeasureTheory Matrix in
example :
    ∃ μ : ProbabilityMeasure Path, MeasurePreserving shift μ μ ∧ (matrix μ).cRank ≤ (128 : ℕ) ∧
      ∀ (s : ℕ) (start β : Fin s → ℝ) (A : Bool → Matrix (Fin s) (Fin s) ℝ),
        (∀ i, 0 ≤ start i) → (∀ i, 0 ≤ β i) → (∀ b i j, 0 ≤ A b i j) →
        ¬(∀ w, mass (law μ) w = dotProduct start ((matrixWord A w).mulVec β)) :=
  SignedExample.exists_general

example {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ¬ ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℕ, 1 ≤ s → ∀ P : Family, Stationary P →
        (hankelMatrix P).cRank ≤ s → Rate.rate d P ≤ Rate.capacity d - κ :=
  QuantifierChecks.no_common_rank_gap hd hd1

#print axioms BDC.OrbitBridge.retained_orbit
#print axioms BDC.OrbitBridge.retained_atom
#print axioms BDC.SignedExample.exists_general
#print axioms BDC.HiddenSupport.no_nonnegative_terminal
#print axioms BDC.QuantifierChecks.no_common_rank_gap
end BDC.RevisionGate
