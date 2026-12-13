import BDC.ExteriorCondition

/-! Buffered conditional probabilities for nonstationary path measures, using
the correct marginal cylinder probability at each raw position. -/
namespace BDC.Exterior
open BDC.Cylinders BDC.Information BDC.TwoSided BDC.ExteriorAtoms BDC.ExteriorSigma MeasureTheory Set
noncomputable section

private theorem later (s : ℤ) (k : ℕ) (v : Word) :
    MeasurableSet[observed (ray s)] (word (s+k) v) := by
  let f (z : PathLaw.Path) (j : ℕ) := z (k+j)
  have mf : Measurable f := measurable_pi_lambda _ (fun j => measurable_pi_apply (k+j))
  refine ⟨f ⁻¹' BDC.InvariantRank.wordAtom v,mf (BDC.InvariantRank.measurable_wordAtom _),?_⟩
  have eq : f ∘ ray s=ray (s+k) := by funext x j;change x (s+↑(k+j))=x (s+k+j);congr 1;omega
  change (f ∘ ray s) ⁻¹' _ = (ray (s+k)) ⁻¹' _
  rw [eq]
  rfl

theorem core_event_of_bounds (μ : Measure Path) [IsProbabilityMeasure μ] {g i j : ℕ} {c C : ℝ}
    (hc : 0<c) (hC : 0<C) (h : EventBounds μ g c C) (hi : g ≤ i) (hj : g ≤ j)
    (s : ℤ) (w : Word) (E : Set Path) (hE : MeasurableSet[observed (outside s (s+i+w.length+j))] E) :
    let W := word (s+i) w
    (c^2/C*μ.real W)*μ.real E ≤ μ.real (E ∩ W) ∧ μ.real (E ∩ W) ≤ (C^2/c*μ.real W)*μ.real E := by
  apply extend μ _ (measurable_outside ..) _ (measurable_word _ _) _ _ _ E hE
  intro n a
  dsimp only
  rw [outside_atom]
  let u := List.ofFn (fun b : Fin n => (a b.rev).1)
  let v := List.ofFn (fun b => (a b).2)
  let U := word (s-n) u
  let V := word (s+i+w.length+j) v
  let W := word (s+i) w
  have pU : MeasurableSet[observed (past s)] U := by
    simpa only [U,u,List.length_ofFn] using past_meas_word s u
  have fV : MeasurableSet[observed (ray (s+i+w.length+j))] V := future_meas_word .. 
  have pW : MeasurableSet[observed (past (s+i+w.length))] W := by
    simpa only [add_sub_cancel_right] using past_meas_word (s+i+w.length) w
  have fW : MeasurableSet[observed (ray (s+i))] W := future_meas_word ..
  have fdV : MeasurableSet[observed (ray (s+i))] V := by simpa only [Nat.cast_add,←add_assoc] using later (s+i) (w.length+j) v
  have boundW := h (s+i+w.length) j hj W V pW fV
  have boundU := h s i hi U (W∩V) pU (fW.inter fdV)
  have fV' : MeasurableSet[observed (ray (s+↑(i+w.length+j)))] V := by
    rw [show s+↑(i+w.length+j)=s+i+w.length+j by push_cast;ring]
    exact fV
  have boundE := h s (i+w.length+j) (by omega) U V pU fV'
  have low : 0≤c^2/C*μ.real W := mul_nonneg (div_nonneg (sq_nonneg _) hC.le) measureReal_nonneg
  have high : 0≤C^2/c*μ.real W := mul_nonneg (div_nonneg (sq_nonneg _) hc.le) measureReal_nonneg
  change _*μ.real (U∩V) ≤ μ.real ((U∩V)∩W) ∧ μ.real ((U∩V)∩W) ≤ _*μ.real (U∩V)
  rw [inter_right_comm U V W,inter_assoc]
  constructor
  · calc
      _ ≤ _ := mul_le_mul_of_nonneg_left boundE.2 low
      _ = c*μ.real U*(c*μ.real W*μ.real V) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left boundW.1 (mul_nonneg hc.le measureReal_nonneg)).trans boundU.1
  · calc
      _ ≤ _ := boundU.2.trans (mul_le_mul_of_nonneg_left boundW.2 (mul_nonneg hC.le measureReal_nonneg))
      _ = (C^2/c*μ.real W)*(c*μ.real U*μ.real V) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left boundE.1 high

theorem core_conditional_of_bounds (μ : Measure Path) [IsProbabilityMeasure μ] {g i j : ℕ} {c C : ℝ}
    (hc : 0<c) (hC : 0<C) (h : EventBounds μ g c C) (hi : g ≤ i) (hj : g ≤ j) (s : ℤ) (w : Word) :
    let m := observed (outside s (s+i+w.length+j))
    let W := word (s+i) w
    ∀ᵐ x ∂μ, c^2/C*μ.real W ≤ μ[W.indicator (fun _ => (1:ℝ)) | m] x ∧
      μ[W.indicator (fun _ => (1:ℝ)) | m] x ≤ C^2/c*μ.real W :=
  conditional_of_events μ _ (measurable_outside ..).comap_le _ (measurable_word ..) _ _
    (core_event_of_bounds μ hc hC h hi hj s w)

/-- Conditioning on a supported core controls any event in either entire
outward raw ray. -/
theorem conditional_outward (μ : Measure Path) [IsProbabilityMeasure μ] {g j : ℕ} {c C : ℝ}
    (h : EventBounds μ g c C) (hj : g ≤ j) (s : ℤ) (w : Word) (hw : 0<μ.real (word s w)) :
    (∀ E : Set Path, MeasurableSet[observed (ray (s+w.length+j))] E →
      μ.real (word s w ∩ E) / μ.real (word s w) ≤ C*μ.real E) ∧
    (∀ E : Set Path, MeasurableSet[observed (past (s-j))] E →
      μ.real (E ∩ word s w) / μ.real (word s w) ≤ C*μ.real E) := by
  constructor
  · intro E hE
    have hm := past_meas_word (s+w.length) w
    rw [add_sub_cancel_right] at hm
    have hi := (h (s+w.length) j hj _ E hm hE).2
    exact (div_le_iff₀ hw).mpr (by simpa only [mul_right_comm] using hi)
  · intro E hE
    have hm := future_meas_word (s-j+j) w
    have t : s-j+j=s := by omega
    rw [t] at hm
    have hi := h (s-j) j hj E (word s w) hE
    rw [t] at hi
    exact (div_le_iff₀ hw).mpr (hi hm).2

/-- The gap condition uses the traditional relative deviation on every
positive-probability pair. Null marginals automatically give a null
intersection. -/
theorem ratio_iff (μ : Measure Path) [IsProbabilityMeasure μ] (g : ℕ) (η : ℝ) :
    EventBounds μ g (1-η) (1+η) ↔
      ∀ s : ℤ, ∀ j : ℕ, g ≤ j → ∀ A B : Set Path, MeasurableSet[observed (past s)] A →
        MeasurableSet[observed (ray (s+j))] B → 0<μ.real A → 0<μ.real B →
        |μ.real (A∩B)/(μ.real A*μ.real B)-1|≤η := by
  constructor
  · intro h s j hj A B hA hB ap bp
    obtain ⟨hl,hu⟩ := h s j hj A B hA hB
    rw [mul_assoc] at hl hu
    have lo := (le_div_iff₀ (mul_pos ap bp)).mpr hl
    have hi := (div_le_iff₀ (mul_pos ap bp)).mpr hu
    rw [abs_le];constructor <;> linarith
  · intro h s j hj A B hA hB
    rcases (measureReal_nonneg (μ:=μ) (s:=A)).eq_or_lt with z|ap
    · have e := measureReal_mono_null (μ:=μ) (inter_subset_left (s:=A) (t:=B)) z.symm
      simp [←z,e]
    rcases (measureReal_nonneg (μ:=μ) (s:=B)).eq_or_lt with z|bp
    · have e := measureReal_mono_null (μ:=μ) (inter_subset_right (s:=A) (t:=B)) z.symm
      simp [←z,e]
    obtain ⟨lo,up⟩ := abs_le.mp (h s j hj A B hA hB ap bp)
    rw [mul_assoc,mul_assoc]
    constructor
    · apply (le_div_iff₀ (mul_pos ap bp)).mp; linarith
    · apply (div_le_iff₀ (mul_pos ap bp)).mp; linarith

end
end BDC.Exterior
