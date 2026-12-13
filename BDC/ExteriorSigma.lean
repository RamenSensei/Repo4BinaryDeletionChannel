import BDC.PathLaw

/-! Passing from finite word atoms to all events in the sigma-algebra of an
infinite observation, including events that couple its left and right rays. -/
namespace BDC.ExteriorSigma
open MeasureTheory Set Topology Filter
open scoped ENNReal symmDiff BigOperators
noncomputable section

def front {D : Type*} (n : ℕ) (x : ℕ → D) (i : Fin n) : D := x i.val

variable {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSingletonClass D] [Fintype D]
variable (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℕ → D) (hf : Measurable f)

private theorem measurable_front (n : ℕ) : Measurable (front (D:=D) n) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)

include hf in
private theorem approx (E : Set Ω) (hE : MeasurableSet[(inferInstance : MeasurableSpace (ℕ→D)).comap f] E)
    {ε : ℝ} (hε : 0<ε) :
    ∃ (n : ℕ) (S : Finset (Fin n → D)), μ.real (E ∆ ((front n ∘ f) ⁻¹' (S:Set _))) < ε := by
  classical
  obtain ⟨B,hB,rfl⟩ := hE
  let ν := μ.map f
  have algebra : IsSetAlgebra (measurableCylinders (fun _ : ℕ => D)) :=
    ⟨empty_mem_measurableCylinders _, fun {_} h => compl_mem_measurableCylinders h,
      fun {_ _} h k => union_mem_measurableCylinders h k⟩
  obtain ⟨C,hC,h⟩ := (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite ν algebra
    generateFrom_measurableCylinders.symm).approx B hB (measure_ne_top ν B) ε hε
  have cB : MeasurableSet C := (generateFrom_measurableCylinders (α:=fun _ : ℕ=>D)) ▸ MeasurableSpace.measurableSet_generateFrom hC
  have ht := ((ENNReal.toReal_lt_toReal (measure_ne_top ν _) ENNReal.ofReal_ne_top).mpr h)
  rw [ENNReal.toReal_ofReal hε.le] at ht
  change (μ.map f).real (B ∆ C) < ε at ht
  rw [map_measureReal_apply hf (hB.symmDiff cB)] at ht
  rw [measurableCylinders_nat] at hC
  simp only [Set.mem_iUnion,Set.mem_singleton_iff] at hC
  obtain ⟨k,S,_,rfl⟩ := hC
  let R (a : Fin (k+1)→D) (i : ↥(Finset.Iic k)) := a ⟨i.val,Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩
  exact ⟨k+1,(R ⁻¹' S).toFinset,by
    simp only [Set.coe_toFinset]
    rw [Set.preimage_symmDiff] at ht
    exact ht⟩

private theorem finite_atom_sum {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (F : Ω → A) (hF : Measurable F) (W : Set Ω) (S : Finset A) :
    μ.real (F ⁻¹' (S:Set _) ∩ W) = ∑ a ∈ S, μ.real (F ⁻¹' {a} ∩ W) := by
  have e := sum_measureReal_preimage_singleton (μ:=μ.restrict W) S (f:=F) (fun a _ => hF (measurableSet_singleton a))
  simpa only [measureReal_restrict_apply (hF (Set.Finite.measurableSet (Set.toFinite (S:Set _)))),
    fun a => measureReal_restrict_apply (μ:=μ) (s:=W) (hF (measurableSet_singleton a))] using e.symm

include hf in
/-- Uniform joint bounds on finite atoms imply the same inequalities after
testing on an arbitrary measurable event of the entire observation. -/
theorem extend (W : Set Ω) (hW : MeasurableSet W) (l u : ℝ)
    (bounds : ∀ (n : ℕ) (a : Fin n → D), let A := (front n ∘ f) ⁻¹' {a}
      l*μ.real A ≤ μ.real (A ∩ W) ∧ μ.real (A ∩ W) ≤ u*μ.real A)
    (E : Set Ω) (hE : MeasurableSet[(inferInstance : MeasurableSpace (ℕ→D)).comap f] E) :
    l*μ.real E ≤ μ.real (E ∩ W) ∧ μ.real (E ∩ W) ≤ u*μ.real E := by
  classical
  have fin (n : ℕ) (S : Finset (Fin n→D)) :
      let A := (front n ∘ f) ⁻¹' (S:Set _)
      l*μ.real A ≤ μ.real (A ∩ W) ∧ μ.real (A ∩ W) ≤ u*μ.real A := by
    let F := front n ∘ f
    have mF : Measurable F := (measurable_front n).comp hf
    have e := sum_measureReal_preimage_singleton (μ:=μ) S (f:=F) (fun a _ => mF (measurableSet_singleton a))
    dsimp only
    rw [finite_atom_sum μ _ mF W S,←e,Finset.mul_sum,Finset.mul_sum]
    exact ⟨Finset.sum_le_sum (fun a _ => (bounds n a).1),Finset.sum_le_sum (fun a _ => (bounds n a).2)⟩
  choose n S h using (fun j : ℕ => approx μ f hf E hE (show (0:ℝ)<1/((j:ℝ)+1) by positivity))
  let A (j : ℕ) := (front (n j) ∘ f) ⁻¹' ((S j):Set _)
  have mA (j) : MeasurableSet (A j) := ((measurable_front _).comp hf) (Set.Finite.measurableSet (Set.toFinite _))
  have mE := hf.comap_le E hE
  have lim (B : Set Ω) (hB : MeasurableSet B) : Tendsto (fun j => μ.real (A j ∩ B)) atTop (𝓝 (μ.real (E ∩ B))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro j
    rw [Real.dist_eq]
    apply (abs_measureReal_sub_le_measureReal_symmDiff ((mA j).inter hB).nullMeasurableSet (mE.inter hB).nullMeasurableSet).trans
    apply le_trans (measureReal_mono (show (A j ∩ B) ∆ (E ∩ B) ⊆ E ∆ A j by intro x; simp [symmDiff];tauto)) (h j).le
  have base : Tendsto (fun j => μ.real (A j)) atTop (𝓝 (μ.real E)) := by simpa using lim univ MeasurableSet.univ
  exact ⟨le_of_tendsto_of_tendsto' (base.const_mul l) (lim W hW) (fun j => (fin (n j) (S j)).1),
    le_of_tendsto_of_tendsto' (lim W hW) (base.const_mul u) (fun j => (fin (n j) (S j)).2)⟩

end
end BDC.ExteriorSigma
