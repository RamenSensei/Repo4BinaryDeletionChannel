import BDC.BlockPhaseLaw
import BDC.BlockMinimal
import BDC.BlockProjection
import BDC.PeriodicSpectrum

/-! The minimal phase-block matrix for the phase clock of the *same* original
path law. Its total powers converge to the explicitly identified spectral
projection onto the one-dimensional space of fixed vectors. -/
namespace BDC.BlockProjection
open Matrix Submodule Set Filter BDC.SpectralPhases BDC.KoopmanPhases BDC.TwoSided
open BDC.PeriodicSpectrum MeasureTheory
open scoped BigOperators Topology
noncomputable section

variable {μ : ProbabilityMeasure Path} {s : ℕ}

structure PhaseConclusion (S : Phases μ s) (i : Fin S.p) {r : ℕ} (M : Model S.p r (phaseMass S i)) : Prop
    extends Conclusion M S.ρ where
  normalization : dotProduct M.α M.β=1
  rank_one : M.projection.rank=1
  image : LinearMap.range M.projection.mulVecLin=span ℝ {M.β}
  unit_spectrum (z : ℂ) (unit : ‖z‖=1) : z∈spectrum ℂ (complexify M.total) ↔ z=1

/-- The state coordinates may be any minimal realization of this phase. -/
theorem characterize (S : Phases μ s) (i : Fin S.p) {r : ℕ} (M : Model S.p r (phaseMass S i)) :
    PhaseConclusion S i M := by
  let : IsProbabilityMeasure (phaseMeasure S i) := phase_prob S i
  have one : dotProduct M.α M.β=1 := by
    have := M.repr []
    simpa [prodWord,phaseMass,flatten,ExteriorAtoms.word,InvariantRank.wordAtom] using this.symm
  have bn : M.β≠0 := by intro z;rw [z,dotProduct_zero] at one;exact zero_ne_one one
  have an : M.α≠0 := by intro z;rw [z,zero_dotProduct] at one;exact zero_ne_one one
  have H := conclusion M S.decay.1.le S.decay.2 fun u v => by
    refine ⟨S.K*phaseMass S i u*phaseMass S i v,mul_nonneg (mul_nonneg S.prefactor.le measureReal_nonneg) measureReal_nonneg,fun j=>?_⟩
    exact (phase_joint S i u v j).trans_eq (by ring)
  have Pbeta : M.projection.mulVec M.β=M.β := by rw [Model.projection,vecMulVec_mulVec,one,op_smul_eq_smul,one_smul]
  have ran : LinearMap.range M.projection.mulVecLin=span ℝ {M.β} := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      change M.projection.mulVec x ∈ _
      rw [Model.projection,vecMulVec_mulVec,op_smul_eq_smul]
      exact smul_mem _ _ (subset_span (by simp))
    · apply span_le.mpr
      rintro x (rfl : x=M.β)
      exact ⟨M.β,Pbeta⟩
  refine ⟨H,one,by rw [Matrix.rank,ran,finrank_span_singleton bn],ran,fun z unit=>⟨?_,?_⟩⟩
  · intro spec
    obtain ⟨C,_,bd⟩ := H.bound
    simpa using root_of_geometric (p:=1) M.total M.projection S.decay.1.le S.decay.2
      (fun j a b=>by simpa only [one_mul,Model.projection,vecMulVec_apply] using bd j a b) z unit spec
  · rintro rfl
    have aP : vecMul M.α M.projection=M.α := by rw [Model.projection,vecMul_vecMulVec,one,one_smul]
    have left : vecMul M.α M.total = M.α := by
      calc
        _ = vecMul (vecMul M.α M.projection) M.total := by rw [aP]
        _ = _ := by rw [vecMul_vecMul,H.right,aP]
    apply (mem_iff_left _ _).mpr
    refine ⟨fun k=>(M.α k : ℂ),?_,?_⟩
    · intro zero;apply an;funext k;change M.α k=0
      exact Complex.ofReal_eq_zero.mp (congrFun zero k)
    · rw [one_smul];funext k
      have e := congrArg Complex.ofReal (congrFun left k)
      change (∑ a,(M.α a:ℂ)*(M.total a k:ℂ))=(M.α k:ℂ)
      simpa only [vecMul,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul] using e

/-- Starting with the original law and its real Hankel rank, every phase of
the specified clock has a minimal block model and its rank-one projection. -/
theorem all_phases (pres : MeasurePreserving shift μ μ) (rk : (PathResults.matrix μ).cRank≤s)
    (S : Phases μ s) (i : Fin S.p) : ∃ r, ∃ M : Model S.p r (phaseMass S i), PhaseConclusion S i M := by
  obtain ⟨r,⟨M⟩⟩ := BlockMinimal.exists_model (phaseMass S i) (finite_rows_phase pres rk S i)
  exact ⟨r,M,characterize S i M⟩

/-- The exponentially small matrix entry bound uses a single prefactor
across every phase and every coordinate of the chosen minimal models. -/
theorem uniform (pres : MeasurePreserving shift μ μ) (rk : (PathResults.matrix μ).cRank≤s)
    (S : Phases μ s) : ∃ (r : Fin S.p→ℕ) (M : ∀ i, Model S.p (r i) (phaseMass S i)),
      (∀ i, PhaseConclusion S i (M i)) ∧ ∃ C : ℝ, 0≤C ∧ ∀ i (j : ℕ) (a b : Fin (r i)),
        |((M i).total^j) a b-(M i).β a*(M i).α b|≤C*S.ρ^j := by
  choose r M result using all_phases pres rk S
  choose D nn bd using fun i => (result i).bound
  refine ⟨r,M,result,∑ i,D i,Finset.sum_nonneg fun i _=>nn i,fun i j a b=>?_⟩
  exact (bd i j a b).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (s:=Finset.univ) (fun k _=>nn k) (Finset.mem_univ i)) (pow_nonneg S.decay.1.le _))

/-- The period, each conditional phase, and every phase-block realization
are produced from an ergodic two-sided law of finite real Hankel rank. -/
theorem exists_clock (μ : ProbabilityMeasure Path) (erg : Ergodic shift μ) (s : ℕ)
    (rk : (PathResults.matrix μ).cRank≤s) :
    ∃ S : Phases μ s, ∀ i : Fin S.p, ∃ r, ∃ M : Model S.p r (phaseMass S i), PhaseConclusion S i M := by
  obtain ⟨S⟩ := exists_phases μ erg s rk
  exact ⟨S,all_phases erg.toMeasurePreserving rk S⟩

end
end BDC.BlockProjection
