import BDC.TailPartition
import BDC.ConditionalRank
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! The finite phase permutation is a single cycle for an ergodic source. -/
namespace BDC.PhaseCycle
open BDC.PathLaw BDC.Cylinders BDC.TailRank BDC.TailPartition MeasureTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section

theorem iterate_phase {μ : Measure Path} (pres : MeasurePreserving shift μ μ)
    {F : Finset (Set Path)} (π : Equiv.Perm F) (hπ : ∀ i : F, i.val =ᵐ[μ] shift ⁻¹' (π i).val)
    (n : ℕ) (i : F) : i.val =ᵐ[μ] shift^[n] ⁻¹' ((π^n) i).val := by
  induction n generalizing i with
  | zero => simp only [Function.iterate_zero,Set.preimage_id_eq,pow_zero,Equiv.Perm.one_apply]; rfl
  | succ n ih =>
    rw [Function.iterate_succ,Set.preimage_comp,pow_succ]
    exact (hπ i).trans (pres.quasiMeasurePreserving.preimage_ae_eq (ih (π i)))

/-- Every atom is invariant modulo null sets under one common positive shift power. -/
theorem common_period {μ : Measure Path} (pres : MeasurePreserving shift μ μ)
    {F : Finset (Set Path)} (π : Equiv.Perm F) (hπ : ∀ i : F, i.val =ᵐ[μ] shift ⁻¹' (π i).val) :
    ∃ p : ℕ, 0 < p ∧ ∀ i : F, shift^[p] ⁻¹' i.val =ᵐ[μ] i.val := by
  refine ⟨orderOf π,orderOf_pos π,fun i => ?_⟩
  simpa only [pow_orderOf_eq_one,Equiv.Perm.one_apply] using (iterate_phase pres π hπ (orderOf π) i).symm

/-- All of the finite phase atoms lie on the same permutation orbit in an ergodic law. -/
theorem single_cycle {μ : Measure Path} [IsProbabilityMeasure μ] (erg : Ergodic shift μ)
    {F : Finset (Set Path)} (atoms : Atoms μ F) (π : Equiv.Perm F)
    (hπ : ∀ i : F, i.val =ᵐ[μ] shift ⁻¹' (π i).val) (a b : F) : π.SameCycle a b := by
  classical
  let U := ⋃ i : {i : F // π.SameCycle a i}, i.val.val
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun i => tail_measurable (atoms.piece _ i.val.2).tail)
  have every : ∀ᵐ x ∂μ, ∀ i : F, (x ∈ i.val ↔ shift x ∈ (π i).val) :=
    ae_all_iff.mpr (fun i => (hπ i).mono (fun _ hx => Iff.of_eq hx))
  have inv : shift ⁻¹' U =ᵐ[μ] U := by
    filter_upwards [every] with x move
    apply propext
    change shift x ∈ U ↔ x ∈ U
    simp only [U,Set.mem_iUnion]
    constructor
    · rintro ⟨i,hit⟩
      exact ⟨⟨π.symm i.val,i.2.symm_apply_right⟩,(move (π.symm i.val)).mpr (by simpa using hit)⟩
    · rintro ⟨i,hit⟩
      exact ⟨⟨π i.val,i.2.apply_right⟩,(move i.val).mp hit⟩
  have incl (i : F) (h : π.SameCycle a i) : i.val ⊆ U :=
    Set.subset_iUnion (fun j : {i : F // π.SameCycle a i} => j.val.val) ⟨i,h⟩
  have positive : μ U ≠ 0 := fun h =>
    (atoms.piece _ a.2).positive (measure_mono_null (incl _ (.refl _ _)) h)
  obtain empty | full := erg.quasiErgodic.ae_empty_or_univ₀ hU.nullMeasurableSet inv
  · exact (positive (by simpa using empty)).elim
  · by_contra hb
    have no : Disjoint b.val U := by
      rw [Set.disjoint_left]
      intro x hx inU
      obtain ⟨i,hxi⟩ := Set.mem_iUnion.mp inU
      have ne : b ≠ i.val := fun e => hb (e ▸ i.2)
      exact Set.disjoint_left.mp (atoms.disjoint b.2 i.val.2 (Subtype.val_injective.ne ne)) hx hxi
    have null : μ Uᶜ = 0 := by simpa using full
    exact (atoms.piece _ b.2).positive (measure_mono_null (show b.val ⊆ Uᶜ from fun _ hx hy => Set.disjoint_left.mp no hx hy) null)

/-- Every phase-conditional probability is stationary for the appropriate power of the shift. -/
theorem conditional_preserving {μ : Measure Path} [IsProbabilityMeasure μ] (pres : MeasurePreserving shift μ μ)
    {E : Set Path} (hE : MeasurableSet E) (p : ℕ) (h : shift^[p] ⁻¹' E =ᵐ[μ] E) :
    MeasurePreserving (shift^[p]) (ProbabilityTheory.cond μ E) (ProbabilityTheory.cond μ E) := by
  have restricted := (pres.iterate p).restrict_preimage hE
  rw [Measure.restrict_congr_set h] at restricted
  exact restricted.smul_measure _

end
end BDC.PhaseCycle
