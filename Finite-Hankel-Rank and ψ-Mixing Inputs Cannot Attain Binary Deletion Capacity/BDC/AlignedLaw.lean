import BDC.PathJoint
import BDC.PhaseMixing
import BDC.WindowCoords

/-! The Hankel law at phase-aligned cuts retains finite predictive dimension.
The normalization can assign zero mass to words of positive unconditioned mass. -/
namespace BDC.AlignedLaw
open BDC.PathLaw BDC.PathJoint BDC.Cylinders BDC.Source BDC.InvariantRank BDC.ConditionalRank
open BDC.TailRank BDC.PhaseCycle MeasureTheory ProbabilityTheory Set Submodule
noncomputable section

abbrev Words (p : ℕ) := {w : Word // p ∣ w.length}
def cat {p : ℕ} (u v : Words p) : Words p :=
  ⟨u.val ++ v.val,by simpa only [List.length_append] using dvd_add u.2 v.2⟩
def empty (p : ℕ) : Words p := ⟨[],dvd_zero p⟩
def weight (ν : Measure Path) {p : ℕ} (u : Words p) := ν.real (wordAtom u.val)
def H (ν : Measure Path) {p : ℕ} (u v : Words p) := weight ν (cat u v)

theorem aligned_power {μ : Measure Path} (pres : MeasurePreserving shift μ μ)
    (p : ℕ) {E : Set Path} (period : shift^[p] ⁻¹' E =ᵐ[μ] E) (u : Words p) :
    shift^[u.val.length] ⁻¹' E =ᵐ[μ] E := by
  obtain ⟨k,e⟩ := u.2
  rw [e,Function.iterate_mul]
  exact (pres.iterate p).quasiMeasurePreserving.preimage_iterate_ae_eq k period

theorem finite_rows (P : Family) (s : ℕ) (hs : MinorsVanish s P)
    (μ : Measure Path) [IsProbabilityMeasure μ] (hm : ∀ n, Matches P n μ)
    (pres : MeasurePreserving shift μ μ) (E : Set Path) (hE : MeasurableSet E) (p : ℕ)
    (period : shift^[p] ⁻¹' E =ᵐ[μ] E) :
    FiniteDimensional ℝ (span ℝ (range (H (cond μ E) (p := p)))) := by
  let X := (rowSpace P).comap wordTests
  obtain ⟨r,hr⟩ := Cardinal.lt_aleph0.mp ((row_rank_le P s hs).trans_lt Cardinal.natCast_lt_aleph0)
  let : FiniteDimensional ℝ (rowSpace P) := Module.finite_of_rank_eq_nat hr
  let embed : X →ₗ[ℝ] (rowSpace P) := (wordTests.comp X.subtype).codRestrict _ (fun σ => σ.2)
  have : FiniteDimensional ℝ X := FiniteDimensional.of_injective embed (fun _ _ h =>
    Subtype.ext (wordTests_injective (congrArg Subtype.val h)))
  let observe : X →ₗ[ℝ] (Words p → ℝ) :=
    { toFun := fun σ v => (μ E)⁻¹.toReal * σ.val (E ∩ wordAtom v.val),
      map_add' := by intro x y; funext v; simp [mul_add],
      map_smul' := by intro c x; funext v; simp [mul_left_comm] }
  have le : span ℝ (range (H (cond μ E) (p := p))) ≤ LinearMap.range observe := by
    apply span_le.mpr
    rintro _ ⟨u,rfl⟩
    let C := wordAtom u.val
    let σ := future μ C u.val.length
    have mem : σ ∈ X := future_mem P μ hm u.val le_rfl
    refine ⟨⟨σ,mem⟩,?_⟩
    funext v
    change (μ E)⁻¹.toReal * future μ C u.val.length (E ∩ wordAtom v.val) =
      ((cond μ E) (wordAtom (u.val ++ v.val))).toReal
    rw [future_apply _ _ _ _ (hE.inter (measurable_wordAtom _)),cond_apply hE,ENNReal.toReal_mul,word_append]
    apply congrArg ((μ E)⁻¹.toReal * ·)
    apply congrArg ENNReal.toReal
    apply measure_congr
    have eq := aligned_power pres p period u
    filter_upwards [eq] with x hx
    apply propext
    change (x ∈ wordAtom u.val ∧ shift^[u.val.length] x ∈ E ∧
      shift^[u.val.length] x ∈ wordAtom v.val) ↔ x ∈ E ∧ x ∈ wordAtom u.val ∧ _
    exact ⟨fun h => ⟨hx.mp h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,hx.mpr h.1,h.2.2⟩⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)

/-- Both marginal bounds on the aligned Hankel entries, including impossible words. -/
theorem marginal_bound (ν : Measure Path) [IsProbabilityMeasure ν] (p : ℕ)
    (pres : MeasurePreserving shift^[p] ν ν) (u v : Words p) :
    |H ν u v| ≤ weight ν u ∧ |H ν u v| ≤ weight ν v := by
  change |ν.real (wordAtom (u.val ++ v.val))| ≤ _ ∧ |ν.real (wordAtom (u.val ++ v.val))| ≤ _
  rw [abs_of_nonneg measureReal_nonneg,word_append]
  refine ⟨measureReal_mono inter_subset_left,?_⟩
  obtain ⟨k,e⟩ := u.2
  rw [e,Function.iterate_mul]
  apply (measureReal_mono inter_subset_right).trans_eq
  exact (pres.iterate k).measureReal_preimage (measurable_wordAtom _).nullMeasurableSet

end
end BDC.AlignedLaw
