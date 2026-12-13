import BDC.SpectralPhases
import BDC.ExteriorCoordinates

/-! Strong mixing of each phase of the original path measure under its period shift. -/
namespace BDC.KoopmanPhases
open MeasureTheory ProbabilityTheory Set Filter BDC.TwoSided BDC.SpectralPhases
open scoped ENNReal symmDiff Topology
noncomputable section

abbrev phaseMeasure {μ : ProbabilityMeasure Path} {s : ℕ} (S : Phases μ s) (i : Fin S.p) :=
  cond (μ : Measure Path) (S.event i)

theorem phase_prob {μ : ProbabilityMeasure Path} {s : ℕ} (S : Phases μ s) (i : Fin S.p) :
    IsProbabilityMeasure (phaseMeasure S i) := by
  apply cond_isProbabilityMeasure
  have p : 0 < (S.p : ℝ) := by exact_mod_cast S.positive
  intro h
  have e := (measureReal_eq_zero_iff (measure_ne_top (μ:Measure Path) (S.event i))).2 h
  rw [S.weight] at e; exact (inv_pos.mpr p).ne' e

private theorem index_shift (n : ℕ) (x : Path) (t : ℤ) : shift^[n] x t = x (t+n) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply'];change shift^[n] x (t+1) = _;rw [ih];congr 1;omega

private theorem approx (ν : Measure Path) [IsFiniteMeasure ν] {A : Set Path} (hA : MeasurableSet A)
    {ε : ℝ} (hε : 0<ε) : ∃ C ∈ measurableCylinders (fun _ : ℤ=>Bool), ν.real (A ∆ C) < ε := by
  have alg : IsSetAlgebra (measurableCylinders fun _ : ℤ => Bool) :=
    ⟨empty_mem_measurableCylinders _, fun {_} h => compl_mem_measurableCylinders h,
      fun {_ _} h k => union_mem_measurableCylinders h k⟩
  obtain ⟨C,hC,h⟩ := (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite ν alg
    generateFrom_measurableCylinders.symm).approx A hA (measure_ne_top ν A) ε hε
  exact ⟨C,hC,by simpa [Measure.real, ENNReal.toReal_ofReal hε.le] using
    ((ENNReal.toReal_lt_toReal (measure_ne_top ν _) ENNReal.ofReal_ne_top).mpr h)⟩

private theorem aligned {μ : ProbabilityMeasure Path} {s : ℕ} (S : Phases μ s) (i : Fin S.p)
    {C D : Set Path} (hC : C ∈ measurableCylinders (fun _ : ℤ=>Bool))
    (hD : D ∈ measurableCylinders (fun _ : ℤ=>Bool)) :
    Tendsto (fun n => (phaseMeasure S i).real (C ∩ shift^[S.p*n] ⁻¹' D)) atTop
      (𝓝 ((phaseMeasure S i).real C * (phaseMeasure S i).real D)) := by
  let ν := phaseMeasure S i
  letI := phase_prob S i
  obtain ⟨c,U,mU,rfl⟩ := (mem_measurableCylinders C).mp hC
  obtain ⟨d,V,mV,rfl⟩ := (mem_measurableCylinders D).mp hD
  obtain ⟨u,hu⟩ := c.finite_toSet.bddAbove
  obtain ⟨v,hv⟩ := d.finite_toSet.bddBelow
  let a := (u+1).toNat
  let b := (-v).toNat
  have pa : (a:ℤ) ≤ (S.p:ℤ)*a := by exact_mod_cast Nat.le_mul_of_pos_left a S.positive
  have pb : (b:ℤ) ≤ (S.p:ℤ)*b := by exact_mod_cast Nat.le_mul_of_pos_left b S.positive
  have pastC : MeasurableSet[BDC.Exterior.observed (BDC.Exterior.past ((S.p:ℤ)*a))] (cylinder (α:=fun _ : ℤ=>Bool) c U) := by
    rw [Exterior.past_coordinates]
    letI : MeasurableSpace Path := cylinderEvents (X:=fun _ : ℤ=>Bool) (Iio ((S.p:ℤ)*a))
    apply mU.preimage
    apply measurable_pi_lambda; intro j
    apply measurable_cylinderEvent_apply
    have bound := hu j.property
    change j.val < (S.p:ℤ)*a
    dsimp [a] at *;omega
  have measD : MeasurableSet (cylinder (α:=fun _ : ℤ=>Bool) d V) := mV.cylinder d
  have corr (j : ℕ) : |ν.real (cylinder (α:=fun _ : ℤ=>Bool) c U ∩ shift^[S.p*(j+(a+b))] ⁻¹' cylinder (α:=fun _ : ℤ=>Bool) d V) -
      ν.real (cylinder (α:=fun _ : ℤ=>Bool) c U)*ν.real (cylinder (α:=fun _ : ℤ=>Bool) d V)| ≤ S.K*S.ρ^j*ν.real (cylinder (α:=fun _ : ℤ=>Bool) c U)*ν.real (cylinder (α:=fun _ : ℤ=>Bool) d V) := by
    let n := j+(a+b)
    have futureD : MeasurableSet[Exterior.observed (ray ((S.p:ℤ)*a+(S.p*j:ℕ)))]
        (shift^[S.p*n] ⁻¹' cylinder (α:=fun _ : ℤ=>Bool) d V) := by
      rw [Exterior.future_coordinates]
      letI : MeasurableSpace Path := cylinderEvents (X:=fun _ : ℤ=>Bool) (Ici ((S.p:ℤ)*a+(S.p*j:ℕ)))
      change MeasurableSet[_] ((fun x => fun l : d => shift^[S.p*n] x l.val) ⁻¹' V)
      apply mV.preimage;apply measurable_pi_lambda;intro l
      simp only [index_shift]
      apply measurable_cylinderEvent_apply
      change (S.p:ℤ)*a+(S.p*j:ℕ) ≤ l.val+(S.p*n:ℕ)
      have lo := hv l.property
      have aux : -v ≤ (b:ℤ) := by dsimp [b];omega
      dsimp [n];push_cast;ring_nf;linarith
    have H := S.relative i a j _ _ pastC futureD
    have mp := (S.stationary i).iterate n
    rw [←Function.iterate_mul] at mp
    simpa only [mp.measureReal_preimage measD.nullMeasurableSet] using H
  have lim : Tendsto (fun j => S.K*S.ρ^j*ν.real (cylinder (α:=fun _ : ℤ=>Bool) c U)*ν.real (cylinder (α:=fun _ : ℤ=>Bool) d V)) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one S.decay.1.le S.decay.2).const_mul S.K).mul_const
      (ν.real (cylinder (α:=fun _ : ℤ=>Bool) c U))).mul_const (ν.real (cylinder (α:=fun _ : ℤ=>Bool) d V))
  apply (tendsto_add_atTop_iff_nat (a+b)).mp
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [lim.eventually_lt_const he] with j hj
  exact (corr j).trans_lt hj

private theorem cylinder_measurable {C : Set Path} (hC : C ∈ measurableCylinders (fun _ : ℤ=>Bool)) :
    MeasurableSet C := by
  obtain ⟨c,U,mU,rfl⟩ := (mem_measurableCylinders C).mp hC
  exact mU.cylinder c

private theorem inter_error (ν : Measure Path) [IsProbabilityMeasure ν] {T : Path→Path}
    (mp : MeasurePreserving T ν ν) {A B C D : Set Path} (mA : MeasurableSet A) (mB : MeasurableSet B)
    (mC : MeasurableSet C) (mD : MeasurableSet D) :
    |ν.real (A ∩ T ⁻¹' B)-ν.real (C ∩ T ⁻¹' D)| ≤ ν.real (A ∆ C)+ν.real (B ∆ D) := by
  apply (abs_measureReal_sub_le_measureReal_symmDiff (mA.inter (mp.measurable mB)).nullMeasurableSet
    (mC.inter (mp.measurable mD)).nullMeasurableSet).trans
  have sub : (A ∩ T ⁻¹' B) ∆ (C ∩ T ⁻¹' D) ⊆ (A ∆ C) ∪ T ⁻¹' (B ∆ D) := by
    intro x; simp only [Set.mem_symmDiff,Set.mem_inter_iff,Set.mem_union,Set.mem_preimage]; tauto
  refine (measureReal_mono sub).trans ?_
  simpa only [mp.measureReal_preimage (mB.symmDiff mD).nullMeasurableSet] using
    measureReal_union_le (μ:=ν) (A ∆ C) (T ⁻¹' (B ∆ D))

private theorem product_error (ν : Measure Path) [IsProbabilityMeasure ν] {A B C D : Set Path}
    (mA : MeasurableSet A) (mB : MeasurableSet B) (mC : MeasurableSet C) (mD : MeasurableSet D) :
    |ν.real C * ν.real D - ν.real A * ν.real B| ≤ ν.real (A ∆ C)+ν.real (B ∆ D) := by
  have eA := abs_measureReal_sub_le_measureReal_symmDiff (μ:=ν) mA.nullMeasurableSet mC.nullMeasurableSet
  have eB := abs_measureReal_sub_le_measureReal_symmDiff (μ:=ν) mB.nullMeasurableSet mD.nullMeasurableSet
  rw [abs_sub_comm] at eA eB
  calc
    _ = |(ν.real C-ν.real A)*ν.real D + ν.real A*(ν.real D-ν.real B)| := by congr 1;ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_nonneg measureReal_nonneg,abs_of_nonneg (measureReal_nonneg (μ:=ν) (s:=A))]
      exact add_le_add (by simpa using mul_le_mul eA (measureReal_le_one (μ:=ν)) measureReal_nonneg measureReal_nonneg)
        (by simpa using mul_le_mul (measureReal_le_one (μ:=ν)) eB (abs_nonneg _) zero_le_one)

/-- The probability of two arbitrary measurable path events, with the second
translated by `n` full periods, tends to the product in each conditional phase law. -/
theorem mixing {μ : ProbabilityMeasure Path} {s : ℕ} (S : Phases μ s) (i : Fin S.p)
    {A B : Set Path} (mA : MeasurableSet A) (mB : MeasurableSet B) :
    Tendsto (fun n => (phaseMeasure S i).real (A ∩ shift^[S.p*n] ⁻¹' B)) atTop
      (𝓝 ((phaseMeasure S i).real A * (phaseMeasure S i).real B)) := by
  let ν := phaseMeasure S i
  letI := phase_prob S i
  rw [Metric.tendsto_nhds];intro ε he
  obtain ⟨C,cC,eC⟩ := approx ν mA (show 0<ε/8 by linarith)
  obtain ⟨D,cD,eD⟩ := approx ν mB (show 0<ε/8 by linarith)
  have mC := cylinder_measurable cC
  have mD := cylinder_measurable cD
  have lim := (Metric.tendsto_nhds.mp (aligned S i cC cD)) (ε/2) (by linarith)
  filter_upwards [lim] with n hn
  have mp := (S.stationary i).iterate n
  rw [←Function.iterate_mul] at mp
  have e1 := inter_error ν mp mA mB mC mD
  have e2 := product_error ν mA mB mC mD
  change |ν.real (A ∩ shift^[S.p*n] ⁻¹' B) - ν.real A*ν.real B| < ε
  change |ν.real (C ∩ shift^[S.p*n] ⁻¹' D) - ν.real C*ν.real D| < ε/2 at hn
  exact (abs_sub_le _ (ν.real (C ∩ shift^[S.p*n] ⁻¹' D)) _).trans_lt (by linarith [abs_sub_le (ν.real (C ∩ shift^[S.p*n] ⁻¹' D)) (ν.real C*ν.real D) (ν.real A*ν.real B)])

end
end BDC.KoopmanPhases
