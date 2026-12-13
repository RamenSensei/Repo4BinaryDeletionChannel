import BDC.PhaseCycle
import BDC.ReverseHahn

/-! On every finite tail phase, separated events mix under a common shift power.
The convergence is uniform in the future event for each fixed test event. -/
namespace BDC.PhaseMixing
open BDC.PathLaw BDC.Cylinders BDC.TailRank BDC.TailPartition BDC.PhaseCycle MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section

abbrev futureSigma (n : ℕ) : MeasurableSpace Path :=
  MeasurableSpace.comap (shift^[n]) inferInstance

theorem futureSigma_le (n : ℕ) : futureSigma n ≤ (inferInstance : MeasurableSpace Path) :=
  (measurable_shift.iterate n).comap_le

theorem futureSigma_antitone : Antitone futureSigma := by
  intro i j ij E hE
  obtain ⟨B,hB,e⟩ := hE
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ij
  exact ⟨shift^[k] ⁻¹' B,(measurable_shift.iterate k) hB,by rw [← e,Nat.add_comm i,Function.iterate_add,Set.preimage_comp]⟩

theorem tail_iff (E : Set Path) : TailEvent E ↔ ∀ n, MeasurableSet[futureSigma n] E := by
  constructor <;> intro h n <;> obtain ⟨B,hB,e⟩ := h n <;> exact ⟨B,hB,e.symm⟩

def centered (ν : Measure Path) [IsProbabilityMeasure ν] (A : Set Path) : SignedMeasure Path :=
  (ν.restrict A).toSignedMeasure - ν.real A • ν.toSignedMeasure

theorem centered_apply (ν : Measure Path) [IsProbabilityMeasure ν] (A B : Set Path) (hB : MeasurableSet B) :
    centered ν A B = ν.real (A ∩ B) - ν.real A * ν.real B := by
  simp only [centered,sub_apply,smul_apply,smul_eq_mul,Measure.toSignedMeasure_apply_measurable hB,
    measureReal_restrict_apply hB,inter_comm B A]

theorem centered_of_trivial (ν : Measure Path) [IsProbabilityMeasure ν] (A T : Set Path)
    (ht : MeasurableSet T) (triv : ν T = 0 ∨ ν Tᶜ = 0) : centered ν A T = 0 := by
  rw [centered_apply _ _ _ ht]
  rcases triv with h | h
  · have z := measure_mono_null (Set.inter_subset_right (s := A) (t := T)) h
    simp [Measure.real,z,h]
  · have full : T =ᵐ[ν] univ := by simpa using h
    have eq : (A ∩ T : Set Path) =ᵐ[ν] A := by
      filter_upwards [full] with x hx
      apply propext
      exact ⟨fun h => h.1, fun h => ⟨h,hx.mpr trivial⟩⟩
    simp [Measure.real,measure_congr eq,measure_congr full]

theorem trivial_cond (μ : Measure Path) [IsProbabilityMeasure μ] {F : Finset (Set Path)} (hF : Atoms μ F)
    (i : F) (T : Set Path) (ht : TailEvent T) :
    cond μ i.val T = 0 ∨ cond μ i.val Tᶜ = 0 := by
  have hm := tail_measurable (hF.piece _ i.2).tail
  rcases hF.atom _ i.2 _ ht with h | h
  · left; simp [cond_apply hm, h]
  · right; simp [cond_apply hm, h]

/-- Strong mixing on the phase process, with each fixed past event against all measurable
future events at once. Time is counted in blocks of p raw symbols. -/
theorem phase_mixing (μ : Measure Path) [IsProbabilityMeasure μ] (pres : MeasurePreserving shift μ μ)
    {F : Finset (Set Path)} (hF : Atoms μ F) (i : F) (p : ℕ) (hp : 0 < p)
    (period : shift^[p] ⁻¹' i.val =ᵐ[μ] i.val) (A : Set Path) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ k ≥ n, ∀ B : Set Path, MeasurableSet B →
      |(cond μ i.val).real (A ∩ shift^[p*k] ⁻¹' B) -
        (cond μ i.val).real A * (cond μ i.val).real B| < ε := by
  let ν := cond μ i.val
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure (hF.piece _ i.2).positive
  have st : MeasurePreserving shift^[p] ν ν :=
    conditional_preserving pres (tail_measurable (hF.piece _ i.2).tail) p period
  have null (B : Set Path) (hB : ∀ n, MeasurableSet[futureSigma n] B) : centered ν A B = 0 :=
    centered_of_trivial ν A B (futureSigma_le 0 _ (hB 0)) (trivial_cond μ hF i B ((tail_iff B).mpr hB))
  obtain ⟨n,h⟩ := ReverseHahn.eventual_abs (centered ν A) futureSigma futureSigma_antitone futureSigma_le null ε hε
  refine ⟨n,fun k hk B hB => ?_⟩
  have le : n ≤ p*k := hk.trans (Nat.le_mul_of_pos_left k hp)
  have bound := h (p*k) le (shift^[p*k] ⁻¹' B) ⟨B,hB,rfl⟩
  rw [centered_apply _ _ _ ((measurable_shift.iterate _) hB)] at bound
  have eq : ν.real (shift^[p*k] ⁻¹' B) = ν.real B := by
    simpa only [Function.iterate_mul] using (st.iterate k).measureReal_preimage hB.nullMeasurableSet
  rwa [eq] at bound

end
end BDC.PhaseMixing
