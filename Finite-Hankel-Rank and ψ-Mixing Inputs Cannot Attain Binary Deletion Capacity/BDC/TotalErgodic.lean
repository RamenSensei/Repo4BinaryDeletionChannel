import BDC.CyclicMean
import BDC.PathJoint

/-! TIT Lemma 3. A positive separated comparison on the aligned grid rules out
a nontrivial Borel invariant event for every positive power of its shift. -/
namespace BDC.TotalErgodic
open BDC.PathLaw BDC.Cylinders BDC.Source BDC.CyclicGeometry BDC.CyclicMean
open BDC.ConditionalRank BDC.InvariantRank BDC.PathJoint MeasureTheory Set Topology Filter
open scoped ENNReal symmDiff BigOperators
noncomputable section

private theorem matching_exists (P : Family) (right : ∀ w, mass P w = mass P (w++[false])+mass P (w++[true]))
    (total : ∀ n, ∑ a, marginal P n a = 1) : ∃ μ : ProbabilityMeasure Path, ∀ n, Matches P n μ := by
  let K (n : ℕ) := {μ : ProbabilityMeasure Path | Matches P n μ}
  have closed (n : ℕ) : IsClosed (K n) := by
    change IsClosed {μ : ProbabilityMeasure Path | ∀ a : Fin n → Bool, (μ : Measure Path).real (atom a) = _}
    simp only [ofPred_forall]
    refine isClosed_iInter fun a => isClosed_eq ?_ continuous_const
    simp only [ProbabilityMeasure.measureReal_eq_coe_coeFn]
    exact NNReal.continuous_coe.comp (continuous_iff_continuousAt.mpr fun μ =>
      ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id (clopen_atom a))
  have desc (n : ℕ) : K (n+1) ⊆ K n := by
    intro μ h a
    rw [atom_snoc_split,measureReal_union (atom_snoc_disjoint a) (clopen_atom _).isOpen.measurableSet,
      h (Fin.snoc a false),h (Fin.snoc a true)]
    simpa only [marginal,List.ofFn_succ',Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append]
      using (right (List.ofFn a)).symm
  have inhabited (n : ℕ) : (K n).Nonempty := by
    have pr : IsProbabilityMeasure (finiteApprox P n) := by
      constructor
      rw [finiteApprox,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
      simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => marginal_nonneg P n a),total,ENNReal.ofReal_one]
    exact ⟨⟨finiteApprox P n,pr⟩,finiteApprox_atom P⟩
  obtain ⟨μ,hμ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K desc inhabited
    (closed 0).isCompact closed
  exact ⟨μ,mem_iInter.mp hμ⟩

private theorem finite_mass (μ : Measure Path) [IsFiniteMeasure μ] {n : ℕ} (T : Finset (Fin n → Bool)) :
    μ.real (initial n ⁻¹' (T:Set _)) = ∑ a ∈ T, μ.real (atom a) := by
  simpa only [inter_univ] using finite_event_mass μ T univ MeasurableSet.univ

private theorem shifted_inter (μ : Measure Path) [IsFiniteMeasure μ] (A : Set Path)
    (n j : ℕ) (T : Finset (Fin n → Bool)) :
    μ.real (A ∩ shift^[j] ⁻¹' (initial n ⁻¹' (T:Set _))) =
      ∑ b ∈ T, μ.real (A ∩ shift^[j] ⁻¹' atom b) := by
  have am := measurable_initial n (Set.Finite.measurableSet (Set.toFinite (T:Set _)))
  have read (U : Set Path) (hu : MeasurableSet U) :
      ((μ.restrict A).map (shift^[j])).real U = μ.real (A ∩ shift^[j] ⁻¹' U) := by
    rw [map_measureReal_apply (measurable_shift.iterate _) hu,measureReal_restrict_apply ((measurable_shift.iterate _) hu),inter_comm]
  simpa only [read _ am,read _ (clopen_atom _).isOpen.measurableSet] using
    finite_mass ((μ.restrict A).map (shift^[j])) T

private theorem padded {n m : ℕ} (hm : n ≤ m) (T : Set (Fin n → Bool)) :
    ∃ U : Finset (Fin m → Bool), initial m ⁻¹' (U:Set _) = initial n ⁻¹' T := by
  classical
  exact ⟨((fun x : Fin m → Bool => fun i : Fin n => x (Fin.castLE hm i)) ⁻¹' T).toFinset,by
    simp [initial,Set.preimage];rfl⟩

variable {P : Family} (S : System P) (i : Fin S.h)

private theorem law_eq (μ : Measure Path) [IsProbabilityMeasure μ] (hm : ∀ n, Matches (S.phases i) n μ) :
    law μ = S.phases i := by
  funext w
  apply Subtype.ext
  have e := hm w.length w.get
  simpa only [← wordAtom_ofFn,List.ofFn_get,marginal,law,mass] using e

private theorem preserves (μ : Measure Path) [IsProbabilityMeasure μ] (hm : ∀ n, Matches (S.phases i) n μ)
    (j : ℕ) (hj : S.h ∣ j) : MeasurePreserving (shift^[j]) μ μ := by
  let f := shift^[j]
  have mf : Measurable f := measurable_shift.iterate j
  let : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map mf.aemeasurable
  refine ⟨mf,ext_path (fun n a => ?_)⟩
  rw [map_measureReal_apply mf (clopen_atom a).isOpen.measurableSet,hm]
  have e := finite_event_mass μ (Finset.univ : Finset (Fin j → Bool)) (f ⁻¹' atom a) (mf (clopen_atom _).isOpen.measurableSet)
  have hm' (m : ℕ) (u : Fin m → Bool) : μ.real (atom u) = mass (S.phases i) (List.ofFn u) := hm m u
  simp only [Finset.coe_univ,Set.preimage_univ,univ_inter,f,atom_append,hm',List.ofFn_fin_append] at e
  exact e.trans (aligned_prefix S i hj (List.ofFn a))

private theorem separated (μ : Measure Path) [IsProbabilityMeasure μ] (hm : ∀ n, Matches (S.phases i) n μ)
    {n g : ℕ} (hn : S.h ∣ n) (hg : S.h ∣ g) (bg : S.G ≤ g)
    (T U : Finset (Fin n → Bool)) :
    S.c * μ.real (initial n ⁻¹' (T:Set _)) * μ.real (initial n ⁻¹' (U:Set _)) ≤
      μ.real ((initial n ⁻¹' (T:Set _)) ∩ shift^[n+g] ⁻¹' (initial n ⁻¹' (U:Set _))) := by
  have mu := measurable_initial n (Set.Finite.measurableSet (Set.toFinite (U:Set _)))
  rw [finite_event_mass μ T _ ((measurable_shift.iterate _) mu),finite_mass μ T,finite_mass μ U]
  simp_rw [shifted_inter]
  calc
    _ = ∑ a ∈ T, ∑ b ∈ U, S.c * μ.real (atom a) * μ.real (atom b) := by
      simp only [← Finset.mul_sum,← Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      have lo := (S.aligned i g bg hg (List.ofFn a) (List.ofFn b) (by simpa using hn) (by simpa using hn)).1
      rw [← law_eq S i μ hm,joint_eq_event] at lo
      simpa only [mass,law,wordAtom_ofFn,List.length_ofFn] using lo

/-- The probability extension of any given phase is ergodic under every
positive multiple of the block stride, even without finite Hankel rank. -/
theorem ergodic_power (μ : Measure Path) [IsProbabilityMeasure μ] (hm : ∀ n, Matches (S.phases i) n μ)
    (j : ℕ) (hj : 0 < j) (dj : S.h ∣ j) : Ergodic (shift^[j]) μ := by
  classical
  have pres := preserves S i μ hm j dj
  refine ⟨pres,⟨?_⟩⟩
  intro E hE inv
  rw [eventuallyConst_set']
  by_contra! h
  simp only [ae_eq_empty,ae_eq_univ] at h
  have ep : 0 < μ.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm ((measureReal_ne_zero_iff (measure_ne_top μ _)).mpr h.1))
  have cp : 0 < μ.real Eᶜ := lt_of_le_of_ne measureReal_nonneg (Ne.symm ((measureReal_ne_zero_iff (measure_ne_top μ _)).mpr h.2))
  let C := S.c*(μ.real E/2)*(μ.real Eᶜ/2)
  have hc : 0 < C := mul_pos (mul_pos S.lower_pos (half_pos ep)) (half_pos cp)
  let ε := min (μ.real E/2) (min (μ.real Eᶜ/2) (C/3))
  have eps : 0 < ε := lt_min (half_pos ep) (lt_min (half_pos cp) (by positivity))
  obtain ⟨n,U,b⟩ := approximate_event μ hE eps
  let k := j*n
  have nk : n ≤ k := Nat.le_mul_of_pos_left _ hj
  obtain ⟨T,eq⟩ := padded nk U
  let V := initial k ⁻¹' (T:Set _)
  have near : μ.real (E ∆ V) < ε := by dsimp [V]; rwa [eq]
  have mv : MeasurableSet V := measurable_initial k (Set.Finite.measurableSet (Set.toFinite _))
  have dkn : S.h ∣ k := dvd_mul_of_dvd_left dj _
  let g := j*(S.G+1)
  have dg : S.h ∣ g := dvd_mul_of_dvd_left dj _
  have gsize : S.G ≤ g := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hj)
  have sep := separated S i μ hm dkn dg gsize T Tᶜ
  simp only [Finset.coe_compl,Set.preimage_compl] at sep
  change S.c * μ.real V * μ.real Vᶜ ≤ μ.real (V ∩ shift^[k+g] ⁻¹' Vᶜ) at sep
  have dist := abs_le.mp (abs_measureReal_sub_le_measureReal_symmDiff (μ:=μ) hE.nullMeasurableSet mv.nullMeasurableSet)
  have d1 : μ.real E/2 ≤ μ.real V := by
    have := min_le_left (μ.real E/2) (min (μ.real Eᶜ/2) (C/3)); dsimp [ε] at near; linarith
  have d2 : μ.real Eᶜ/2 ≤ μ.real Vᶜ := by
    have b2 : ε ≤ μ.real Eᶜ/2 := (min_le_right ..).trans (min_le_left ..)
    rw [probReal_compl_eq_one_sub hE] at cp b2 ⊢
    rw [probReal_compl_eq_one_sub mv]; linarith
  have low : C ≤ μ.real (V ∩ shift^[k+g] ⁻¹' Vᶜ) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left d1 S.lower_pos.le) d2 (half_pos cp).le
      (mul_nonneg S.lower_pos.le measureReal_nonneg)).trans sep
  have invp (t : ℕ) : (shift^[j])^[t] ⁻¹' E = E := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ,Set.preimage_comp,ih,inv]
  have sz : k+g = j*(n+(S.G+1)) := (Nat.mul_add ..).symm
  let f := shift^[k+g]
  have fi : f ⁻¹' E = E := by dsimp [f]; rw [sz,Function.iterate_mul]; exact invp _
  have fp : MeasurePreserving f μ μ := preserves S i μ hm _ (dvd_add dkn dg)
  have incl : V ∩ f ⁻¹' Vᶜ ⊆ (E ∆ V) ∪ f ⁻¹' (E ∆ V) := by
    rintro x ⟨hx,hx'⟩
    by_cases he : x ∈ E
    · right
      have ex : f x ∈ E := by change x ∈ f ⁻¹' E; rwa [fi]
      exact Or.inl ⟨ex,hx'⟩
    · left; exact Or.inr ⟨hx,he⟩
  have up := (measureReal_mono (μ:=μ) incl).trans (measureReal_union_le _ _)
  rw [fp.measureReal_preimage (hE.symmDiff mv).nullMeasurableSet] at up
  have eco : ε ≤ C/3 := (min_le_right ..).trans (min_le_right ..)
  change μ.real (V ∩ f ⁻¹' Vᶜ) ≤ _ at up
  change C ≤ μ.real (V ∩ f ⁻¹' Vᶜ) at low
  linarith

theorem phase_path (S : System P) (i : Fin S.h) :
    ∃ μ : ProbabilityMeasure Path, (∀ n, Matches (S.phases i) n μ) ∧
      ∀ j, 0 < j → S.h ∣ j → Ergodic (shift^[j]) μ := by
  obtain ⟨μ,hm⟩ := matching_exists (S.phases i) (S.consistent i).2.2 (phase_total S i)
  exact ⟨μ,hm,fun j hj dj => ergodic_power S i μ hm j hj dj⟩

/-- The ordinary stationary law satisfying the manuscript's comparison is
totally ergodic under the single-symbol shift. -/
theorem ordinary {P : Family} (hp : Stationary P) (g : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (bounds : ProductBounds P g c C) (μ : Measure Path) [IsProbabilityMeasure μ]
    (hm : ∀ n, Matches P n μ) (k : ℕ) (hk : 0 < k) : Ergodic (shift^[k]) μ := by
  let S : System P := {
    h := 1
    positive := by decide
    phases := fun _ => P
    consistent := fun _ => ⟨hp.1,fun w => (P w).property.1,hp.2.2⟩
    move := fun _ w => (hp.2.1 w).symm
    average := fun w => by simp
    G := g
    divisible := one_dvd _
    c := c
    C := C
    lower_pos := hc
    upper_pos := hC
    aligned := fun _ j hj _ u v _ _ => bounds j hj u v}
  exact ergodic_power S (0 : Fin 1) μ hm k hk (one_dvd _)

end
end BDC.TotalErgodic
