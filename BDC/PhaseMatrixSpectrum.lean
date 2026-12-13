import BDC.PhaseMatrixRows
import BDC.PeriodicSpectrum
import BDC.KoopmanPhases
import Mathlib.Topology.Instances.Matrix

/-! The peripheral spectrum and aligned power projection of the original
minimal signed real representation, using exactly the path phase clock. -/
namespace BDC.PhaseMatrixSpectrum
open BDC.Cylinders BDC.HiddenMarkov BDC.SpectralPhases BDC.PhaseMatrixPowers
open BDC.PeriodicSpectrum Matrix Submodule Set MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section

private theorem projector {r : ℕ} (T L : Matrix (Fin r) (Fin r) ℝ) (p : ℕ)
    (C ρ : ℝ) (hn : 0≤ρ) (hr : ρ<1)
    (bd : ∀ j : ℕ, ∀ i k, |(T^(p*j)) i k-L i k|≤C*ρ^j) :
    L*L=L ∧ T^p*L=L ∧ L*T^p=L := by
  let M := T^p
  have decay : Tendsto (fun j : ℕ=>C*ρ^j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hn hr).const_mul C
  have lim (i k) : Tendsto (fun j : ℕ=>(M^j) i k) atTop (𝓝 (L i k)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq,M,←pow_mul]
    exact squeeze_zero (fun j=>abs_nonneg _) (fun j=>bd j i k) decay
  have all : Tendsto (fun j : ℕ=>M^j) atTop (𝓝 L) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (lim i)
  have plus := (tendsto_add_atTop_iff_nat 1).2 all
  have twice : Tendsto (fun n : ℕ=>n+n) atTop atTop := by
    apply tendsto_atTop.mpr;intro b;filter_upwards [eventually_ge_atTop b] with n hn;omega
  have eq1 : L*L=L := tendsto_nhds_unique (all.mul all)
    (by simpa only [Function.comp_def,pow_add] using all.comp twice)
  have eq2 : M*L=L := tendsto_nhds_unique (all.const_mul M) (by simpa only [pow_succ'] using plus)
  have eq3 : L*M=L := tendsto_nhds_unique (all.mul_const M) (by simpa only [pow_succ] using plus)
  exact ⟨eq1,eq2,eq3⟩

/-- All conclusions refer to the supplied phase decomposition and the same
minimal realization. The limiting projection is fixed on each side by
the pth power of the total matrix. -/
theorem characterize {μ : ProbabilityMeasure TwoSided.Path}
    (pres : MeasurePreserving TwoSided.shift μ μ) {s : ℕ} (S : Phases μ s)
    (rk : (PathResults.matrix μ).cRank≤s) {r : ℕ} (α β : Fin r→ℝ)
    (A : Bool → Matrix (Fin r) (Fin r) ℝ)
    (repr : ∀ w,mass (PathResults.law μ) w=dotProduct α ((matrixWord A w).mulVec β))
    (reach : span ℝ (range (fun v => (matrixWord A v).mulVec β))=⊤)
    (see : ∀ f, (∀ u, dotProduct α ((matrixWord A u).mulVec f)=0) → f=0) :
    (∀ z : ℂ, ‖z‖=1 → (z∈spectrum ℂ (complexify (total A)) ↔ z^S.p=1)) ∧
    ∃ L : Matrix (Fin r) (Fin r) ℝ, ∃ C : ℝ, 0≤C ∧ L*L=L ∧
      (total A)^S.p*L=L ∧ L*(total A)^S.p=L ∧
      ∀ j : ℕ, ∀ i k, |((total A)^(S.p*j)) i k-L i k|≤C*S.ρ^j := by
  obtain ⟨L,C,nn,bd⟩:=geometric pres S α β A repr reach see
  obtain ⟨row,ind,step⟩ := PhaseMatrixRows.rotating pres S rk α β A repr reach
  obtain ⟨id,left,right⟩ := projector (total A) L S.p C S.ρ S.decay.1.le S.decay.2 bd
  exact ⟨fun z hz => ⟨root_of_geometric _ L S.decay.1.le S.decay.2 bd z hz,mem_of_rotating S.positive _ row ind step z⟩,L,C,nn,id,left,right,bd⟩

/-- The unit-modulus eigenvalues of the real total matrix after
complexification agree with the eigenfrequencies of the actual two-sided
Koopman operator on complex square-integrable functions. -/
theorem matrix_koopman {μ : ProbabilityMeasure TwoSided.Path}
    (pres : MeasurePreserving TwoSided.shift μ μ) {s : ℕ} (S : Phases μ s)
    (rk : (PathResults.matrix μ).cRank≤s) {r : ℕ} (α β : Fin r→ℝ)
    (A : Bool → Matrix (Fin r) (Fin r) ℝ)
    (repr : ∀ w,mass (PathResults.law μ) w=dotProduct α ((matrixWord A w).mulVec β))
    (reach : span ℝ (range (fun v => (matrixWord A v).mulVec β))=⊤)
    (see : ∀ f, (∀ u, dotProduct α ((matrixWord A u).mulVec f)=0) → f=0)
    (z : ℂ) (unit : ‖z‖=1) :
    z∈spectrum ℂ (complexify (total A)) ↔ ∃ f : Lp ℂ 2 (μ:Measure TwoSided.Path),
      f≠0 ∧ Lp.compMeasurePreserving TwoSided.shift pres f=z • f :=
  ((characterize pres S rk α β A repr reach see).1 z unit).trans
    (KoopmanPhases.eigen_iff μ pres S z unit).symm

/-- A reader-facing statement starting with an ergodic two-sided probability
measure and its finite real Hankel rank. Matrix minimality, stationarity,
the phase clock, and the spectral assertions are all conclusions. -/
theorem exists_model (μ : ProbabilityMeasure TwoSided.Path) (erg : Ergodic TwoSided.shift μ)
    (s : ℕ) (rk : (PathResults.matrix μ).cRank≤s) :
    ∃ (S : Phases μ s) (r : ℕ) (α β : Fin r→ℝ) (A : Bool→Matrix (Fin r) (Fin r) ℝ),
      (PathResults.matrix μ).cRank = r ∧
      (∀ w,mass (PathResults.law μ) w=dotProduct α ((matrixWord A w).mulVec β)) ∧
      span ℝ (range (fun v => (matrixWord A v).mulVec β))=⊤ ∧
      (∀ f, (∀ u, dotProduct α ((matrixWord A u).mulVec f)=0) → f=0) ∧
      dotProduct α β=1 ∧ vecMul α (total A)=α ∧ (total A).mulVec β=β ∧
      (∀ z : ℂ, ‖z‖=1 → (z∈spectrum ℂ (complexify (total A)) ↔ z^S.p=1)) ∧
      ∃ L : Matrix (Fin r) (Fin r) ℝ, ∃ C : ℝ, 0≤C ∧ L*L=L ∧
        (total A)^S.p*L=L ∧ L*(total A)^S.p=L ∧
        ∀ j : ℕ, ∀ i k, |((total A)^(S.p*j)) i k-L i k|≤C*S.ρ^j := by
  obtain ⟨S⟩ := exists_phases μ erg s rk
  obtain ⟨r,hr⟩ := Cardinal.lt_aleph0.mp (rk.trans_lt Cardinal.natCast_lt_aleph0)
  obtain ⟨α,β,A,repr,reach,see,st⟩ := MinimalRealization.exists_minimal (PathResults.law μ) r
    ((PathResults.matrix_eq μ) ▸ hr)
  obtain ⟨ab,aM,bM⟩ := st (PathResults.stationary μ erg.toMeasurePreserving)
  exact ⟨S,r,α,β,A,hr,repr,reach,see,ab,aM,bM,characterize erg.toMeasurePreserving S rk α β A repr reach see⟩

end
end BDC.PhaseMatrixSpectrum
