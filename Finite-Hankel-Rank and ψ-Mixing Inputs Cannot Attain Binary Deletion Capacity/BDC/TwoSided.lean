import BDC.PathLaw
import BDC.ErgodicMaximum
import BDC.Attainment
import Mathlib.Dynamics.Ergodic.Extreme

/-! Stationary binary processes on the integer lattice and their one-sided factors. -/
namespace BDC.TwoSided
open MeasureTheory Set Filter Topology BDC.Cylinders BDC.Source
open scoped ENNReal
noncomputable section

abbrev Path := ℤ → Bool
def ray (s : ℤ) (x : Path) : PathLaw.Path := fun k => x (s+k)
def shift (x : Path) : Path := fun j => x (j+1)
def atom (s : ℤ) {n : ℕ} (a : Fin n → Bool) : Set Path := ray s ⁻¹' PathLaw.atom a

theorem continuous_ray (s : ℤ) : Continuous (ray s) := continuous_pi fun k => continuous_apply (s+k)
theorem continuous_shift : Continuous shift := continuous_pi fun j => continuous_apply (j+1)

theorem clopen_atom (s : ℤ) {n : ℕ} (a : Fin n → Bool) : IsClopen (atom s a) :=
  (PathLaw.clopen_atom a).preimage (continuous_ray s)

theorem continuous_atom (s : ℤ) {n : ℕ} (a : Fin n → Bool) :
    Continuous (fun μ : ProbabilityMeasure Path => (μ : Measure Path).real (atom s a)) := by
  simp only [ProbabilityMeasure.measureReal_eq_coe_coeFn]
  exact NNReal.continuous_coe.comp (continuous_iff_continuousAt.mpr fun _ =>
    ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id (clopen_atom s a))

private theorem shift_ray (s : ℤ) : PathLaw.shift ∘ ray s = ray (s+1) := by
  funext x k;change x (s+(↑(k+1:ℕ):ℤ))=x ((s+1)+k);congr 1; omega

private theorem ray_shift (s : ℤ) : ray s ∘ shift = ray (s+1) := by
  funext x k;change x ((s+k)+1)=x ((s+1)+k);congr 1; omega

private def fill (s : ℤ) (x : PathLaw.Path) : Path := fun j => x (j-s).toNat
private theorem continuous_fill (s : ℤ) : Continuous (fill s) :=
  continuous_pi fun j => continuous_apply (j-s).toNat

private theorem ray_fill (s : ℤ) : ray s ∘ fill s = id := by
  funext x k;change x ((s+k-s).toNat) = x k;congr 1;omega

/-- Finite-coordinate cylinders depend only on a forward ray with sufficiently
negative starting coordinate. Their coordinate indices need not be consecutive. -/
theorem finite_event {C : Set Path} (hC : C ∈ measurableCylinders (fun _ : ℤ => Bool)) :
    ∃ (n : ℕ) (D : Set PathLaw.Path), MeasurableSet D ∧ C = ray (-(n:ℤ)) ⁻¹' D := by
  obtain ⟨s,S,hS,rfl⟩ := (mem_measurableCylinders C).mp hC
  obtain ⟨l,hl⟩ := s.finite_toSet.bddBelow
  let n := (-l).toNat
  let f (x : PathLaw.Path) (i : s) := x (i.val+(n:ℤ)).toNat
  refine ⟨n,f ⁻¹' S,hS.preimage (measurable_pi_lambda _ fun i => measurable_pi_apply _),?_⟩
  ext x
  change s.restrict x ∈ S ↔ f (ray (-(n:ℤ)) x) ∈ S
  have eq : f (ray (-(n:ℤ)) x) = s.restrict x := by
    funext j
    have lj : l ≤ j.val := hl j.property
    change x (-(n:ℤ)+(↑(j.val+(n:ℤ)).toNat : ℤ)) = x j.val
    congr 1; dsimp [n];omega
  rw [eq]

theorem ext_rays {μ ν : Measure Path} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n : ℕ, μ.map (ray (-(n:ℤ))) = ν.map (ray (-(n:ℤ)))) : μ = ν := by
  apply ext_of_generate_finite (measurableCylinders fun _ : ℤ => Bool)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders _ (by simp)
  intro C hC
  obtain ⟨n,D,hD,rfl⟩ := finite_event hC
  rw [← Measure.map_apply (continuous_ray _).measurable hD,h n,Measure.map_apply (continuous_ray _).measurable hD]

/-- Every stationary one-sided path law extends to an integer-indexed law
whose forward ray at *each* integer has the given distribution. -/
theorem extend (ν : ProbabilityMeasure PathLaw.Path) (pres : MeasurePreserving PathLaw.shift ν ν) :
    ∃ μ : ProbabilityMeasure Path, (∀ s : ℤ, (μ : Measure Path).map (ray s) = ν) ∧
      MeasurePreserving shift μ μ := by
  let K (n : ℕ) := {μ : ProbabilityMeasure Path | μ.map (continuous_ray (-(n:ℤ))).measurable.aemeasurable = ν}
  have closed (n) : IsClosed (K n) := isClosed_eq (ProbabilityMeasure.continuous_map (continuous_ray _)) continuous_const
  have desc (n : ℕ) : K (n+1) ⊆ K n := by
    intro μ h
    apply Subtype.ext
    have e := congrArg ProbabilityMeasure.toMeasure h
    change (μ : Measure Path).map (ray (-(↑(n+1:ℕ):ℤ))) = ν at e
    have t := congrArg (Measure.map PathLaw.shift) e
    rw [Measure.map_map PathLaw.measurable_shift (continuous_ray _).measurable,shift_ray,pres.map_eq] at t
    simpa using t
  have inhabited (n : ℕ) : (K n).Nonempty := by
    refine ⟨ν.map (continuous_fill (-(n:ℤ))).measurable.aemeasurable,?_⟩
    apply Subtype.ext
    change ((ν : Measure PathLaw.Path).map (fill (-(n:ℤ)))).map (ray (-(n:ℤ)))=ν
    rw [Measure.map_map (continuous_ray _).measurable (continuous_fill _).measurable,ray_fill,Measure.map_id]
  obtain ⟨μ,hμ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K desc inhabited
    (closed 0).isCompact closed
  have neg (n : ℕ) : (μ : Measure Path).map (ray (-(n:ℤ))) = ν :=
    congrArg ProbabilityMeasure.toMeasure (Set.mem_iInter.mp hμ n)
  have succ (s : ℤ) (hs : (μ : Measure Path).map (ray s)=ν) : (μ : Measure Path).map (ray (s+1))=ν := by
    rw [← shift_ray,← Measure.map_map PathLaw.measurable_shift (continuous_ray _).measurable,hs,pres.map_eq]
  have maps (s : ℤ) : (μ : Measure Path).map (ray s)=ν := by
    cases s with
    | ofNat n =>
      induction n with
      | zero => simpa using neg 0
      | succ n ih => exact succ _ ih
    | negSucc n => exact neg (n+1)
  refine ⟨μ,maps,continuous_shift.measurable,?_⟩
  let : IsProbabilityMeasure ((μ : Measure Path).map shift) := Measure.isProbabilityMeasure_map continuous_shift.measurable.aemeasurable
  apply ext_rays
  intro n
  rw [Measure.map_map (continuous_ray _).measurable continuous_shift.measurable,ray_shift,maps,maps]

/-- Existence and uniqueness from the contiguous finite-word probabilities. -/
theorem exists_unique_law (P : Family) (hP : Stationary P) :
    ∃! μ : ProbabilityMeasure Path, ∀ (s : ℤ) (n : ℕ) (a : Fin n → Bool),
      (μ : Measure Path).real (atom s a) = marginal P n a := by
  obtain ⟨ν,hν⟩ := PathLaw.exists_path_law P hP
  obtain ⟨μ,hm,_⟩ := extend ν (PathLaw.measurePreserving_shift P hP ν hν)
  have mat (s : ℤ) (n : ℕ) (a : Fin n → Bool) : (μ : Measure Path).real (atom s a) = marginal P n a := by
    rw [atom,← map_measureReal_apply (continuous_ray _).measurable (PathLaw.clopen_atom _).isOpen.measurableSet,hm,hν]
  refine ⟨μ,mat,?_⟩
  intro ξ hξ
  apply Subtype.ext
  change (ξ:Measure Path) = (μ:Measure Path)
  apply ext_rays
  intro n
  letI : IsProbabilityMeasure ((ξ : Measure Path).map (ray (-(n:ℤ)))) :=
    Measure.isProbabilityMeasure_map (continuous_ray _).measurable.aemeasurable
  rw [hm];apply PathLaw.ext_path
  intro k a
  rw [map_measureReal_apply (continuous_ray _).measurable (PathLaw.clopen_atom _).isOpen.measurableSet,hν]
  exact hξ _ _ _

private theorem invariant_ray {μ : Measure Path} (pres : MeasurePreserving shift μ μ) (s : ℤ) :
    μ.map (ray (s+1)) = μ.map (ray s) := by
  rw [← ray_shift,← Measure.map_map (continuous_ray _).measurable continuous_shift.measurable,pres.map_eq]

theorem stationary_ray {μ : Measure Path} (pres : MeasurePreserving shift μ μ) (s : ℤ) :
    MeasurePreserving PathLaw.shift (μ.map (ray s)) (μ.map (ray s)) := by
  refine ⟨PathLaw.measurable_shift,?_⟩
  rw [Measure.map_map PathLaw.measurable_shift (continuous_ray _).measurable,shift_ray,invariant_ray pres]

theorem ext_stationary {μ ξ : Measure Path} [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    (pμ : MeasurePreserving shift μ μ) (pξ : MeasurePreserving shift ξ ξ)
    (origin : μ.map (ray 0) = ξ.map (ray 0)) : μ = ξ := by
  apply ext_rays
  intro n
  induction n with
  | zero => simpa using origin
  | succ n ih =>
    have step : -(↑(n+1:ℕ):ℤ)+1 = -(n:ℤ) := by omega
    rw [← invariant_ray pμ,← invariant_ray pξ,step];exact ih

/-- Ergodicity lifts to the stationary two-sided extension. The factor map
at the origin determines each stationary law, so it preserves extremality
in the reverse direction as well. -/
theorem ergodic_of_factor {μ : Measure Path} [IsProbabilityMeasure μ]
    (pres : MeasurePreserving shift μ μ) (erg : Ergodic PathLaw.shift (μ.map (ray 0))) :
    Ergodic shift μ := by
  let r := ray 0
  have mr : Measurable r := (continuous_ray 0).measurable
  letI : IsProbabilityMeasure (μ.map r) := Measure.isProbabilityMeasure_map mr.aemeasurable
  change Ergodic PathLaw.shift (μ.map r) at erg
  apply Ergodic.of_mem_extremePoints
  rw [mem_extremePoints_iff_left]
  refine ⟨⟨pres,inferInstance⟩,?_⟩
  rintro ξ ⟨pξ,hξ⟩ ζ ⟨pζ,hζ⟩ ⟨a,b,ha,hb,hab,hsum⟩
  letI := hξ
  letI := hζ
  letI : IsProbabilityMeasure (ξ.map r) := Measure.isProbabilityMeasure_map mr.aemeasurable
  letI : IsProbabilityMeasure (ζ.map r) := Measure.isProbabilityMeasure_map mr.aemeasurable
  apply ext_stationary pξ pres
  apply (mem_extremePoints_iff_left.mp erg.mem_extremePoints).2 (ξ.map r)
    ⟨stationary_ray pξ 0,inferInstance⟩ (ζ.map r) ⟨stationary_ray pζ 0,inferInstance⟩
  refine ⟨a,b,ha,hb,hab,?_⟩
  simpa only [Measure.map_add _ _ mr,Measure.map_smul] using congrArg (Measure.map r) hsum

/-- A genuinely two-sided stationary and ergodic capacity-achieving process,
with the row-information rate measured by its actual interval marginals. -/
theorem ergodic_maximizer {d : ℝ} (hd : 0≤d) (hd1 : d≤1) :
    ∃ (P : Family) (μ : ProbabilityMeasure Path), Stationary P ∧ BDC.Rate.rate d P = BDC.Rate.capacity d ∧
      (∀ (s : ℤ) (n : ℕ) (a : Fin n → Bool), (μ : Measure Path).real (atom s a) = marginal P n a) ∧
      Ergodic shift μ := by
  obtain ⟨P,ν,hP,best,hν,eν⟩ := ErgodicMaximum.exists_ergodic hd hd1 (Attainment.stationary_maximizer hd hd1)
  obtain ⟨μ,hμ,pμ⟩ := extend ν eν.toMeasurePreserving
  refine ⟨P,μ,hP,best,?_,ergodic_of_factor pμ (hμ 0 ▸ eν)⟩
  intro s n a
  rw [atom,← map_measureReal_apply (continuous_ray _).measurable (PathLaw.clopen_atom _).isOpen.measurableSet,hμ,hν]

end
end BDC.TwoSided
