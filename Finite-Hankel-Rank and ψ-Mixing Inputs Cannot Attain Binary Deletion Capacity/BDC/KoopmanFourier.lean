import BDC.KoopmanPhases
import BDC.PhaseMatrixPowers
import Mathlib.Analysis.InnerProductSpace.MeanErgodic

/-! Fourier–Cesàro correlation on the actual binary path space, using the
complex Hilbert norm and the orthogonal spectral projection of the two-sided shift. -/
namespace BDC.KoopmanFourier
open BDC.TwoSided BDC.ExteriorAtoms MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace BigOperators
noncomputable section

abbrev H (μ : ProbabilityMeasure Path) := Lp ℂ 2 (μ:Measure Path)

/-- The actual one-step Koopman isometry on the complex path Hilbert space. -/
def U {μ : ProbabilityMeasure Path} (pres : MeasurePreserving shift μ μ) : H μ →L[ℂ] H μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ shift pres (E:=ℂ) (p:=2)).toContinuousLinearMap

def twist {μ : ProbabilityMeasure Path} (pres : MeasurePreserving shift μ μ) (ζ : ℂ) : H μ →L[ℂ] H μ :=
  ζ⁻¹ • U pres

/-- The closed fixed space of the frequency-twisted shift. -/
def space {μ : ProbabilityMeasure Path} (pres : MeasurePreserving shift μ μ) (ζ : ℂ) : Submodule ℂ (H μ) :=
  (twist pres ζ).eqLocus (1 : H μ →L[ℂ] H μ)

instance {μ : ProbabilityMeasure Path} (pres : MeasurePreserving shift μ μ) (ζ : ℂ) :
    CompleteSpace (space pres ζ) := by unfold space; infer_instance

theorem mem_space {μ : ProbabilityMeasure Path} (pres : MeasurePreserving shift μ μ) {ζ : ℂ}
    (hz : ζ≠0) (f : H μ) : f ∈ space pres ζ ↔ Lp.compMeasurePreserving shift pres f=ζ • f := by
  change ζ⁻¹ • U pres f=f ↔ U pres f=ζ • f
  constructor
  · intro h;simpa only [smul_inv_smul₀ hz] using congrArg (fun x : H μ=>ζ • x) h
  · intro h;rw [h,inv_smul_smul₀ hz]

/-- Orthogonal projection onto the `ζ`-eigenspace. -/
def projection {μ : ProbabilityMeasure Path} (pres : MeasurePreserving shift μ μ) (ζ : ℂ) (f : H μ) : H μ :=
  ↑((space pres ζ).orthogonalProjectionOnto f)

private theorem iterate_twist {μ : ProbabilityMeasure Path} (pres : MeasurePreserving shift μ μ)
    (ζ : ℂ) (j : ℕ) (f : H μ) : (twist pres ζ)^[j] f = ζ⁻¹^j • (U pres)^[j] f := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih];
                 change ζ⁻¹ • U pres (_ • _) = _;rw [map_smul,smul_smul,pow_succ']

set_option backward.isDefEq.respectTransparency false in
/-- Norm convergence of Fourier averages to the orthogonal projection. -/
theorem fourier {μ : ProbabilityMeasure Path} (pres : MeasurePreserving shift μ μ) (ζ : ℂ)
    (unit : ‖ζ‖=1) (f : H μ) :
    Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • ∑ j ∈ Finset.range n, ζ⁻¹^j • (U pres)^[j] f) atTop
      (𝓝 (projection pres ζ f)) := by
  have op : ‖twist pres ζ‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x;change ‖ζ⁻¹ • Lp.compMeasurePreserving shift pres x‖ ≤ 1*‖x‖
    simp [norm_smul,unit,Lp.norm_compMeasurePreserving]
  have conv := (twist pres ζ).tendsto_birkhoffAverage_orthogonalProjection op f
  change Tendsto _ atTop (𝓝 (projection pres ζ f)) at conv
  convert conv using 1
  ext1 n
  simp only [birkhoffAverage,birkhoffSum,id_eq,iterate_twist]

/-- Complex indicator vector at a measurable path event. -/
def ind (μ : ProbabilityMeasure Path) (A : Set Path) (mA : MeasurableSet A) : H μ :=
  indicatorConstLp 2 mA (measure_ne_top (μ:Measure Path) A) (1:ℂ)

private theorem indicator_inner (μ : ProbabilityMeasure Path) (pres : MeasurePreserving shift μ μ)
    {A B : Set Path} (mA : MeasurableSet A) (mB : MeasurableSet B) (j : ℕ) :
    inner ℂ (ind μ A mA) ((U pres)^[j] (ind μ B mB)) =
      ((μ:Measure Path).real (A ∩ shift^[j] ⁻¹' B):ℂ) := by
  change inner ℂ _ ((Lp.compMeasurePreserving (E:=ℂ) (p:=2) shift pres)^[j] _) = _
  rw [Lp.compMeasurePreserving_iterate]
  unfold ind
  rw [Lp.indicatorConstLp_compMeasurePreserving]
  exact L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜:=ℂ) (μ:=(μ:Measure Path)) mA (mB.preimage (pres.iterate j).measurable)

/-- The Fourier coefficient of actual joint event probabilities converges to the
matrix element of the orthogonal Koopman eigenspace projector. -/
theorem events (μ : ProbabilityMeasure Path) (pres : MeasurePreserving shift μ μ)
    (ζ : ℂ) (unit : ‖ζ‖=1) {A B : Set Path} (mA : MeasurableSet A) (mB : MeasurableSet B) :
    Tendsto (fun n : ℕ => (n:ℂ)⁻¹ * ∑ j ∈ Finset.range n, ζ⁻¹^j *
      ((μ:Measure Path).real (A ∩ shift^[j] ⁻¹' B):ℂ)) atTop
      (𝓝 (inner ℂ (ind μ A mA) (projection pres ζ (ind μ B mB)))) := by
  have conv := (tendsto_const_nhds (x:=ind μ A mA)).inner (𝕜:=ℂ) (fourier pres ζ unit (ind μ B mB))
  simpa only [inner_smul_right,inner_sum,indicator_inner] using conv

private theorem translate_word (j : ℕ) (w : Cylinders.Word) : shift^[j] ⁻¹' word 0 w = word j w := by
  have ray_shift (n : ℕ) (s : ℤ) : ray s ∘ shift^[n] = ray (s+n) := by
    induction n generalizing s with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ',←Function.comp_assoc]
      have eq : ray s ∘ shift=ray (s+1) := by funext x k;change x ((s+k)+1)=x ((s+1)+k);congr 1;omega
      rw [eq,ih];congr 1;omega
  change (ray 0 ∘ shift^[j]) ⁻¹' _ = (ray (j:ℤ)) ⁻¹' _
  rw [ray_shift,zero_add];rfl

/-- The exact paper placements: `u` occupies `[-|u|,-1]` and `v` starts at
`j`. The finite word-gap mass has precisely the orthogonal-projection coefficient
with no length-dependent rotation in this convention. -/
theorem words (μ : ProbabilityMeasure Path) (pres : MeasurePreserving shift μ μ)
    (ζ : ℂ) (unit : ‖ζ‖=1) (u v : Cylinders.Word) :
    Tendsto (fun n : ℕ => (n:ℂ)⁻¹ * ∑ j ∈ Finset.range n, ζ⁻¹^j *
      (Source.joint (PathResults.law μ) j u v:ℂ)) atTop
      (𝓝 (inner ℂ (ind μ _ (measurable_word (-(u.length:ℤ)) u))
        (projection pres ζ (ind μ _ (measurable_word 0 v))))) := by
  have prob (j : ℕ) : (μ:Measure Path).real (word (-(u.length:ℤ)) u ∩ shift^[j] ⁻¹' word 0 v) =
      Source.joint (PathResults.law μ) j u v := by
    rw [translate_word];simpa using ExteriorAtoms.pair (μ:Measure Path) (PathResults.law μ)
      (PathResults.all_marginals μ pres) (-(u.length:ℤ)) j u v
  simpa only [prob] using events μ pres ζ unit (measurable_word (-(u.length:ℤ)) u) (measurable_word 0 v)


/-- The same coefficient expressed directly as the signed finite matrix
sandwich in the manuscript. This holds for every realization of the word law. -/
theorem sandwich {r : ℕ} (μ : ProbabilityMeasure Path) (pres : MeasurePreserving shift μ μ)
    (ζ : ℂ) (unit : ‖ζ‖=1) (α β : Fin r→ℝ) (A : Bool→Matrix (Fin r) (Fin r) ℝ)
    (repr : ∀ w,Cylinders.mass (PathResults.law μ) w = dotProduct α ((HiddenMarkov.matrixWord A w).mulVec β))
    (u v : Cylinders.Word) :
    Tendsto (fun n : ℕ => (n:ℂ)⁻¹ * ∑ j ∈ Finset.range n, ζ⁻¹^j *
      ((dotProduct (Matrix.vecMul α (HiddenMarkov.matrixWord A u)) (((PhaseMatrixPowers.total A)^j).mulVec
        ((HiddenMarkov.matrixWord A v).mulVec β)) : ℝ):ℂ)) atTop
      (𝓝 (inner ℂ (ind μ _ (measurable_word (-(u.length:ℤ)) u))
        (projection pres ζ (ind μ _ (measurable_word 0 v))))) := by
  simpa only [PhaseMatrixPowers.joint_power α β A repr] using words μ pres ζ unit u v

end
end BDC.KoopmanFourier
