import BDC.Consequences
import BDC.Exterior

/-! The capacity and rank statements directly on integer-indexed path laws. -/
namespace BDC.PathResults
open BDC.Cylinders BDC.Information BDC.Source BDC.TwoSided BDC.Rate BDC.ExteriorAtoms MeasureTheory Set Filter
open scoped Topology
noncomputable section

def forward (μ : ProbabilityMeasure Path) : ProbabilityMeasure PathLaw.Path :=
  μ.map (continuous_ray 0).measurable.aemeasurable

def law (μ : ProbabilityMeasure Path) : Family := BDC.ConditionalRank.law (forward μ)

theorem law_word (μ : ProbabilityMeasure Path) (w : Word) :
    mass (law μ) w = (μ : Measure Path).real (word 0 w) :=
  map_measureReal_apply (continuous_ray _).measurable (InvariantRank.measurable_wordAtom _)

theorem stationary (μ : ProbabilityMeasure Path) (pres : MeasurePreserving shift μ μ) : Stationary (law μ) :=
  ConditionalRank.stationary_law (forward μ) (stationary_ray pres 0)

theorem all_marginals (μ : ProbabilityMeasure Path) (pres : MeasurePreserving shift μ μ)
    (s : ℤ) (n : ℕ) (a : Raw n) : (μ : Measure Path).real (atom s a) = marginal (law μ) n a := by
  obtain ⟨ξ,hr,px⟩ := extend (forward μ) (stationary_ray pres 0)
  have e : (μ : Measure Path) = (ξ : Measure Path) := ext_stationary pres px (hr 0).symm
  rw [e,atom,← map_measureReal_apply (continuous_ray _).measurable (PathLaw.clopen_atom _).isOpen.measurableSet,hr]
  exact ConditionalRank.matches_law (forward μ) n a

theorem law_of_matches (μ : ProbabilityMeasure Path) (P : Family)
    (mat : ∀ s n (a : Raw n), (μ : Measure Path).real (atom s a)=marginal P n a) : law μ=P := by
  funext w;apply Subtype.ext
  exact (law_word μ w).trans (single μ P mat 0 w)

def matrix (μ : ProbabilityMeasure Path) : Matrix Word Word ℝ :=
  Matrix.of fun u v => (μ : Measure Path).real (word 0 (u++v))

theorem matrix_eq (μ : ProbabilityMeasure Path) : matrix μ = hankelMatrix (law μ) :=
  funext fun _ => funext fun _ => (law_word _ _).symm

/-- Limit of finite unmarked channel mutual information using the true raw
input marginal at any integer starting site. -/
theorem information_rate {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (μ : ProbabilityMeasure Path)
    (pres : MeasurePreserving shift μ μ) (s : ℤ) :
    Tendsto (fun n : ℕ => mutualInfoBits d (1-d)
      (fun a : Raw n => (μ : Measure Path).real (atom s a))/n) atTop (𝓝 (rate d (law μ))) := by
  simpa only [all_marginals μ pres,blockInfo] using blockInfo_tends_rate hd hd1 _ (stationary μ pres)

/-- The finite real Hankel rank of any stationary two-sided input forces
a strict gap below the operational capacity of fixed-length unmarked codes. -/
theorem finite_rank_gap {d : ℝ} (hd : 0<d) (hd1 : d<1) (μ : ProbabilityMeasure Path)
    (pres : MeasurePreserving shift μ μ) (rank : ∃ s : ℕ, (matrix μ).cRank ≤ s) :
    rate d (law μ) < Operational.operationalCapacity d := by
  rw [Paper.operational_eq_capacity hd hd1]
  apply Paper.finite_rank_nonattainment d hd hd1 _ (stationary μ pres)
  simpa only [matrix_eq] using rank

theorem psi_cylinder_gap {d : ℝ} (hd : 0<d) (hd1 : d<1) (μ : ProbabilityMeasure Path)
    (pres : MeasurePreserving shift μ μ) (mixing : BDC.Source.PsiMixing (law μ)) :
    rate d (law μ) < Operational.operationalCapacity d := by
  rw [Paper.operational_eq_capacity hd hd1]
  exact Paper.psi_nonattainment d hd hd1 _ (stationary μ pres) mixing

/-- The mixing hypothesis here quantifies over every measurable event in the
full past and the full future sigma algebras of the original path measure. -/
theorem psi_gap {d : ℝ} (hd : 0<d) (hd1 : d<1) (μ : ProbabilityMeasure Path)
    (pres : MeasurePreserving shift μ μ) (mixing : BDC.Exterior.PsiMixing μ) :
    rate d (law μ) < Operational.operationalCapacity d :=
  psi_cylinder_gap hd hd1 μ pres ((Exterior.psi_iff μ (law μ) (all_marginals μ pres)).mpr mixing)

/-- A stationary path probability in retained time, with all its interval
probabilities given by independent geometric sampling of the original path. -/
theorem retained_law {d : ℝ} (hd : 0≤d) (hd1 : d<1) (μ : ProbabilityMeasure Path)
    (pres : MeasurePreserving shift μ μ) :
    ∃ ν : ProbabilityMeasure Path, MeasurePreserving shift ν ν ∧
      ∀ (s : ℤ) (w : Word), (ν : Measure Path).real (word s w) = Thinning.retained d (law μ) w := by
  obtain ⟨Q,hQ,hq⟩ := Thinning.retainedFamily_exists hd hd1 _ (stationary μ pres)
  obtain ⟨ν₁,hν₁⟩ := PathLaw.exists_path_law Q hQ
  obtain ⟨ν,hr,pν⟩ := extend ν₁ (PathLaw.measurePreserving_shift Q hQ ν₁ hν₁)
  refine ⟨ν,pν,?_⟩
  apply fun s w => (single ν Q ?_ s w).trans (hq w)
  intro k n a
  rw [atom,← map_measureReal_apply (continuous_ray _).measurable (PathLaw.clopen_atom _).isOpen.measurableSet,hr,hν₁]

/-- The probability law of the retained process is unique on all measurable
events and thinning preserves its cardinal real word Hankel rank. -/
theorem unique_retained_same_rank {d : ℝ} (hd : 0≤d) (hd1 : d<1) (μ : ProbabilityMeasure Path)
    (pres : MeasurePreserving shift μ μ) :
    ∃ ν : ProbabilityMeasure Path, MeasurePreserving shift ν ν ∧
      (∀ s w, (ν : Measure Path).real (word s w) = Thinning.retained d (law μ) w) ∧
      (matrix ν).cRank = (matrix μ).cRank ∧
      ∀ ξ : ProbabilityMeasure Path,
        (∀ s w, (ξ : Measure Path).real (word s w) = Thinning.retained d (law μ) w) → ξ=ν := by
  obtain ⟨Q,hQ,hq,hr⟩ := PrefixOperators.exists_retained_same_rank (law μ) (stationary μ pres) d hd hd1
  obtain ⟨ν,pν,hν⟩ := retained_law hd hd1 μ pres
  have asQ (ξ : ProbabilityMeasure Path)
      (hx : ∀ s w, (ξ : Measure Path).real (word s w) = Thinning.retained d (law μ) w) :
      ∀ s n (a : Raw n), (ξ : Measure Path).real (atom s a)=marginal Q n a := by
    intro s n a
    rw [← word_ofFn]
    exact (hx s _).trans (hq _).symm
  obtain ⟨x,_,unique⟩ := exists_unique_law Q hQ
  refine ⟨ν,pν,hν,?_,?_⟩
  · rw [matrix_eq,matrix_eq,law_of_matches ν Q (asQ ν hν),hr]
  · intro ξ hx
    exact (unique ξ (asQ ξ hx)).trans (unique ν (asQ ν hν)).symm

/-- Every stationary achieving path has an actual retained path law.
Both real word Hankel matrices have rank exceeding every natural number. -/
theorem maximizing_ranks {d : ℝ} (hd : 0<d) (hd1 : d<1) (μ : ProbabilityMeasure Path)
    (pres : MeasurePreserving shift μ μ) (best : rate d (law μ) = Operational.operationalCapacity d) :
    ∃ ν : ProbabilityMeasure Path, MeasurePreserving shift ν ν ∧
      (∀ s w, (ν : Measure Path).real (word s w) = Thinning.retained d (law μ) w) ∧
      ∀ k : ℕ, (k:Cardinal) < (matrix μ).cRank ∧ (k:Cardinal) < (matrix ν).cRank := by
  obtain ⟨ν,pν,hν⟩ := retained_law hd.le hd1 μ pres
  rw [Paper.operational_eq_capacity hd hd1] at best
  refine ⟨ν,pν,hν,?_⟩
  simp only [matrix_eq]
  exact Paper.maximizers_infinite_rank d hd hd1 _ _ (stationary μ pres) best
    (fun w => (law_word ν w).trans (hν 0 w))

/-- Existence in the original path space, operational equality at the
maximizer, and the two infinite-rank assertions in a single statement. -/
theorem ergodic_maximum {d : ℝ} (hd : 0<d) (hd1 : d<1) :
    ∃ μ ν : ProbabilityMeasure Path, Ergodic shift μ ∧ MeasurePreserving shift ν ν ∧
      rate d (law μ) = Operational.operationalCapacity d ∧
      (∀ s w, (ν : Measure Path).real (word s w) = Thinning.retained d (law μ) w) ∧
      ∀ k : ℕ, (k:Cardinal) < (matrix μ).cRank ∧ (k:Cardinal) < (matrix ν).cRank := by
  obtain ⟨P,μ,_,best,mat,erg⟩ := TwoSided.ergodic_maximizer hd.le hd1.le
  have b : rate d (law μ)=Operational.operationalCapacity d := by
    rw [law_of_matches μ P mat,Paper.operational_eq_capacity hd hd1,best]
  obtain ⟨ν,pν,hν,infR⟩ := maximizing_ranks hd hd1 μ erg.toMeasurePreserving b
  exact ⟨μ,ν,erg,pν,b,hν,infR⟩

end
end BDC.PathResults
