import BDC.PhaseMatrixPowers

/-! Conditional future cylinder profiles of the ordered clock belong to the
predictive row space and rotate under the original one-step total matrix. -/
namespace BDC.PhaseMatrixRows
open BDC.Cylinders BDC.HiddenMarkov BDC.Source BDC.PathLaw BDC.InvariantRank BDC.TailRank
open BDC.SpectralPhases BDC.PhaseMatrixPowers Matrix Submodule Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal
noncomputable section

private theorem restricted_periodic (P : Family) (s : ℕ) (rk : MinorsVanish s P)
    (μ : Measure Path) [IsProbabilityMeasure μ] (pres : MeasurePreserving shift μ μ)
    (hm : ∀ n, Matches P n μ) (E : Set Path) (me : MeasurableSet E) (p : ℕ) (pp : 0<p)
    (inv : shift^[p] ⁻¹' E =ᵐ[μ] E) : restricted μ E ∈ rowSpace P := by
  classical
  have rank := row_rank_le P s rk
  obtain ⟨r,hr⟩ := Cardinal.lt_aleph0.mp (rank.trans_lt Cardinal.natCast_lt_aleph0)
  let : FiniteDimensional ℝ (rowSpace P) := Module.finite_of_rank_eq_nat hr
  have periodic (m : ℕ) : shift^[p*m] ⁻¹' E =ᵐ[μ] E := by
    induction m with
    | zero => simp; rfl
    | succ m ih =>
      rw [Nat.mul_succ,Function.iterate_add,Set.preimage_comp]
      exact ((pres.iterate p).quasiMeasurePreserving.preimage_ae_eq ih).trans inv
  obtain ⟨e,_,epos,elim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose n S happrox using fun i => approximate_event μ me (show 0<e i from epos i)
  let f (i : ℕ) := ∑ a ∈ (S i).toFinset, wordTests (future μ (wordAtom (List.ofFn a)) (p*n i))
  have mem (i : ℕ) : f i∈rowSpace P := by
    apply Submodule.sum_mem;intro a _
    exact future_mem P μ hm _ (by simpa only [List.length_ofFn] using Nat.le_mul_of_pos_left (n i) pp)
  apply (rowSpace P).closed_of_finiteDimensional.mem_of_tendsto (b:=atTop) (f:=f) _ (Eventually.of_forall mem)
  apply tendsto_pi_nhds.mpr;intro w
  have bound (i : ℕ) : |f i w-restricted μ E w|≤e i := by
    let T := shift^[p*n i] ⁻¹' wordAtom w
    have mt : MeasurableSet T := (measurable_shift.iterate _) (measurable_wordAtom _)
    have mC : MeasurableSet (initial (n i) ⁻¹' S i) :=
      measurable_initial _ (Set.Finite.measurableSet (Set.toFinite _))
    have R : μ.real (E∩T)=restricted μ E w := by
      have pre := (pres.iterate (p*n i)).measureReal_preimage (me.inter (measurable_wordAtom w)).nullMeasurableSet
      rw [Set.preimage_inter] at pre
      exact (congrArg ENNReal.toReal (measure_congr ((periodic (n i)).inter (Filter.EventuallyEq.rfl (f:=T))).symm)).trans pre
    have C : f i w=μ.real ((initial (n i) ⁻¹' S i)∩T) := by
      rw [←Set.coe_toFinset (S i),finite_event_mass μ _ _ mt]
      simp only [f,Finset.sum_apply]
      apply Finset.sum_congr rfl;intro a _
      exact (future_apply μ _ _ _ (measurable_wordAtom w)).trans (by rw [wordAtom_ofFn])
    rw [C,←R]
    apply (abs_measureReal_sub_le_measureReal_symmDiff (mC.inter mt).nullMeasurableSet (me.inter mt).nullMeasurableSet).trans
    rw [← Set.inter_symmDiff_distrib_right,symmDiff_comm (initial (n i) ⁻¹' S i)]
    exact (measureReal_mono inter_subset_left).trans (happrox i).le
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using squeeze_zero (fun i => abs_nonneg _) bound elim

private def profile {r : ℕ} (β : Fin r→ℝ) (A : Bool → Matrix (Fin r) (Fin r) ℝ) :
    (Fin r→ℝ) →ₗ[ℝ] (Word→ℝ) where
  toFun x v := dotProduct x ((matrixWord A v).mulVec β)
  map_add' x y := by funext v;exact add_dotProduct ..
  map_smul' c x := by funext v;exact smul_dotProduct ..

/-- An independent family of actual predictive rows, cycled by the total
matrix in the same order as the two-sided stationary phase clock. -/
theorem rotating {μ : ProbabilityMeasure TwoSided.Path} (pres : MeasurePreserving TwoSided.shift μ μ)
    {s : ℕ} (S : Phases μ s) (rk : (PathResults.matrix μ).cRank≤s)
    {r : ℕ} (α β : Fin r→ℝ) (A : Bool → Matrix (Fin r) (Fin r) ℝ)
    (repr : ∀ w,mass (PathResults.law μ) w=dotProduct α ((matrixWord A w).mulVec β))
    (reach : span ℝ (range (fun v => (matrixWord A v).mulVec β))=⊤) :
    ∃ row : Fin S.p → Fin r → ℝ, LinearIndependent ℝ row ∧ ∀ i,
      vecMul (row i) (total A)=row ⟨(i.val+1)%S.p,Nat.mod_lt _ S.positive⟩ := by
  let P := PathResults.law μ
  let ν := PathResults.forward μ
  let H := profile β A
  have inj : Function.Injective H := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    apply eq_bot_iff.mpr;intro a zero
    have test (b : Fin r→ℝ) : dotProduct a b=0 := by
      have mem : b∈span ℝ (range (fun v => (matrixWord A v).mulVec β)) := reach ▸ mem_top
      induction mem using Submodule.span_induction with
      | mem y hy => obtain ⟨v,rfl⟩:=hy;exact congrFun (LinearMap.mem_ker.mp zero) v
      | zero => simp
      | add f g hf hg iv iw => rw [dotProduct_add,iv,iw,add_zero]
      | smul c f hf iv => rw [dotProduct_smul,iv,smul_zero]
    change a=0
    funext j;simpa using test (Pi.single j 1)
  have incl : rowSpace P≤LinearMap.range H := by
    apply span_le.mpr
    rintro _ ⟨w,rfl⟩
    refine ⟨vecMul α (matrixWord A w),?_⟩
    funext v;change dotProduct (vecMul α (matrixWord A w)) ((matrixWord A v).mulVec β)=mass P (w++v)
    rw [←dotProduct_mulVec,Matrix.mulVec_mulVec,←append];exact (repr _).symm
  obtain ⟨E,me,dis,_,pos,move,per⟩ := S.oneSided
  have hs := (minorsVanish_iff_hankelRank_le s P).mpr (PathResults.matrix_eq μ ▸ rk)
  have mp : MeasurePreserving shift ν ν := TwoSided.stationary_ray pres 0
  have mem (i) := incl (restricted_periodic P s hs ν mp (ConditionalRank.matches_law ν) (E i) (me i) S.p S.positive (per i))
  choose row hrow using mem
  have indep : LinearIndependent ℝ (fun i => H (row i)) := by
    simpa only [hrow] using disjoint_independent (ν:Measure Path) E me dis pos
  refine ⟨row,indep.of_comp H,fun i=>inj ?_⟩
  let j : Fin S.p := ⟨(i.val+1)%S.p,Nat.mod_lt _ S.positive⟩
  have rot : MeasurePreserving shift ((ν:Measure Path).restrict (E i)) ((ν:Measure Path).restrict (E j)) := by
    have v := mp.restrict_preimage (me j)
    rwa [Measure.restrict_congr_set (move i).symm] at v
  funext v
  have front (x : Word) (b : Bool) : H (row i) (b::x)=dotProduct (vecMul (row i) (A b)) ((matrixWord A x).mulVec β) := by
    change dotProduct _ ((A b*matrixWord A x).mulVec β)=_
    rw [←Matrix.mulVec_mulVec,dotProduct_mulVec]
  have sum : H (vecMul (row i) (total A)) v=H (row i) (false::v)+H (row i) (true::v) := by
    rw [front,front];change dotProduct (vecMul (row i) (A false+A true)) _=_
    rw [vecMul_add,add_dotProduct]
  rw [sum,hrow,hrow]
  change restricted ν (E i) (false::v)+restricted ν (E i) (true::v)=restricted ν (E j) v
  have bit (b : Bool) : wordAtom [b] = {x : Path | x 0=b} := by
    ext x;change (∀ k (hk : k<[b].length),x k=[b][k]) ↔ _
    constructor
    · exact fun h => h 0 (by simp)
    · intro h k hk
      have : k=0 := by simpa using hk
      subst k
      exact h
  have first (b : Bool) : wordAtom (b::v)={x : Path | x 0=b}∩shift ⁻¹' wordAtom v := by
    simpa [bit] using PathJoint.word_append [b] v
  have split : shift ⁻¹' wordAtom v=wordAtom (false::v)∪wordAtom (true::v) := by
    ext x;simp only [first,mem_union,mem_inter_iff,mem_ofPred_eq];cases x 0 <;> simp
  have apart : Disjoint (wordAtom (false::v)) (wordAtom (true::v)) := by
    rw [Set.disjoint_left];intro x h k;rw [first] at h k;exact Bool.false_ne_true (h.1.symm.trans k.1)
  have transfer := rot.measureReal_preimage (measurable_wordAtom v).nullMeasurableSet
  rw [split,measureReal_union apart (measurable_wordAtom _)] at transfer
  simpa only [restricted,measureReal_restrict_apply (measurable_wordAtom _),inter_comm] using transfer

end
end BDC.PhaseMatrixRows
