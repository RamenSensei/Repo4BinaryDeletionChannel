import BDC.CyclicPath

/-! TIT Lemma 3 on integer-indexed paths. A cyclic phase is invariant under
the aligned shift and is ergodic for every positive power of that shift. -/
namespace BDC.TwoSidedPowers
open MeasureTheory Set BDC.TwoSided BDC.Cylinders BDC.Information BDC.CyclicPath BDC.CyclicGeometry BDC.Source
noncomputable section

private theorem commutes (s : ℤ) (k : ℕ) :
    ray s ∘ shift^[k] = PathLaw.shift^[k] ∘ ray s := by
  have h : Function.Semiconj (ray s) shift PathLaw.shift := by
    intro x;funext n;change x ((s+n)+1)=x (s+↑(n+1:ℕ));congr 1;omega
  exact funext (h.iterate_right k)

private theorem projected {μ : Measure Path} {k : ℕ} (st : MeasurePreserving shift^[k] μ μ) (s : ℤ) :
    MeasurePreserving PathLaw.shift^[k] (μ.map (ray s)) (μ.map (ray s)) := by
  refine ⟨PathLaw.measurable_shift.iterate _,?_⟩
  rw [Measure.map_map (PathLaw.measurable_shift.iterate _) (continuous_ray _).measurable,
    ←commutes,←Measure.map_map (continuous_ray _).measurable (continuous_shift.measurable.iterate _),st.map_eq]

/-- Every finite interval lies on some forward ray. Ergodicity of every ray
for a fixed shift power lifts to ergodicity on the full integer lattice. -/
theorem of_rays (μ : Measure Path) [IsProbabilityMeasure μ] (k : ℕ)
    (erg : ∀ s : ℤ, Ergodic PathLaw.shift^[k] (μ.map (ray s))) : Ergodic shift^[k] μ := by
  have ms := continuous_shift.measurable.iterate k
  let : IsProbabilityMeasure (μ.map shift^[k]) := Measure.isProbabilityMeasure_map ms.aemeasurable
  have st : MeasurePreserving shift^[k] μ μ := by
    refine ⟨ms,ext_rays (fun n => ?_)⟩
    rw [Measure.map_map (continuous_ray _).measurable ms,commutes,
      ←Measure.map_map (PathLaw.measurable_shift.iterate _) (continuous_ray _).measurable,
      (erg _).toMeasurePreserving.map_eq]
  apply Ergodic.of_mem_extremePoints
  rw [mem_extremePoints_iff_left]
  refine ⟨⟨st,inferInstance⟩,?_⟩
  rintro ξ ⟨pξ,hξ⟩ ζ ⟨pζ,hζ⟩ ⟨a,b,ha,hb,hab,hsum⟩
  let := hξ
  let := hζ
  apply ext_rays
  intro n
  let r := ray (-(n:ℤ))
  have mr : Measurable r := (continuous_ray _).measurable
  let : IsProbabilityMeasure (μ.map r) := Measure.isProbabilityMeasure_map mr.aemeasurable
  let : IsProbabilityMeasure (ξ.map r) := Measure.isProbabilityMeasure_map mr.aemeasurable
  let : IsProbabilityMeasure (ζ.map r) := Measure.isProbabilityMeasure_map mr.aemeasurable
  apply (mem_extremePoints_iff_left.mp (erg (-(n:ℤ))).mem_extremePoints).2 (ξ.map r)
    ⟨projected pξ _,inferInstance⟩ (ζ.map r) ⟨projected pζ _,inferInstance⟩
  refine ⟨a,b,ha,hb,hab,?_⟩
  simpa only [Measure.map_add _ _ mr,Measure.map_smul] using congrArg (Measure.map r) hsum

/-- Applies to any actual two-sided phase realization, at every integer origin. -/
theorem phase {P : Family} (S : System P) (i : Fin S.h) (μ : Measure Path) [IsProbabilityMeasure μ]
    (mat : ∀ s n (a : Raw n), μ.real (atom s a)=marginal (S.phases (phaseAt S i s)) n a)
    (k : ℕ) (hk : 0<k) (aligned : S.h∣k) : Ergodic shift^[k] μ := by
  apply of_rays
  intro s
  let : IsProbabilityMeasure (μ.map (ray s)) := Measure.isProbabilityMeasure_map (continuous_ray _).measurable.aemeasurable
  apply TotalErgodic.ergodic_power S (phaseAt S i s) _ _ k hk aligned
  intro n a
  rw [map_measureReal_apply (continuous_ray _).measurable (PathLaw.clopen_atom _).isOpen.measurableSet]
  exact mat s n a

theorem phase_exists {P : Family} (S : System P) (i : Fin S.h) :
    ∃ μ : ProbabilityMeasure Path,
      (∀ s n (a : Raw n), (μ:Measure Path).real (atom s a)=marginal (S.phases (phaseAt S i s)) n a) ∧
      ∀ k : ℕ, 0<k → S.h∣k → Ergodic shift^[k] μ := by
  obtain ⟨μ,mat⟩ := CyclicPath.exists_law S i
  exact ⟨μ,mat,phase S i μ mat⟩

/-- Any ordinary stationary process satisfying the separated comparison is
totally ergodic on its original integer-indexed path space. -/
theorem ordinary (P : Family) (hP : Stationary P) (g : ℕ) {c C : ℝ} (hc : 0<c) (hC : 0<C)
    (bounds : ProductBounds P g c C) (μ : Measure Path) [IsProbabilityMeasure μ]
    (mat : ∀ s n (a : Raw n), μ.real (atom s a)=marginal P n a) (k : ℕ) (hk : 0<k) :
    Ergodic shift^[k] μ := by
  apply of_rays
  intro s
  let : IsProbabilityMeasure (μ.map (ray s)) := Measure.isProbabilityMeasure_map (continuous_ray _).measurable.aemeasurable
  apply TotalErgodic.ordinary hP g hc hC bounds _ _ k hk
  intro n a
  rw [map_measureReal_apply (continuous_ray _).measurable (PathLaw.clopen_atom _).isOpen.measurableSet]
  exact mat s n a

end
end BDC.TwoSidedPowers
