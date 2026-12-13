import BDC.PhaseEventMixing
import BDC.MixingEigenvalue
import BDC.KoopmanRoots
import Mathlib.Dynamics.Ergodic.Function

/-! Unit circle point spectrum of the actual Koopman operator on the original
integer-indexed binary source, with the original L² probability norm. -/
namespace BDC.KoopmanPhases
open MeasureTheory ProbabilityTheory Set Filter BDC.TwoSided BDC.SpectralPhases
open scoped ENNReal Topology
noncomputable section

/-- The nonzero `L²` eigenfunctions of the one-step shift have frequencies
whose order divides the number of cyclic mixing components. -/
theorem root_of_eigen (μ : ProbabilityMeasure Path) (pres : MeasurePreserving shift μ μ)
    {s : ℕ} (S : Phases μ s) (ζ : ℂ) (unit : ‖ζ‖ = 1) (f : Lp ℂ 2 (μ:Measure Path))
    (nz : f ≠ 0) (eigen : Lp.compMeasurePreserving shift pres f = ζ • f) : ζ^S.p=1 := by
  have mf : Measurable (f : Path→ℂ) := (Lp.stronglyMeasurable f).measurable
  have step : ∀ᵐ x ∂(μ:Measure Path), f (shift x) = ζ * f x := by
    have E := Lp.coeFn_compMeasurePreserving f pres
    rw [eigen] at E
    exact E.symm.trans (Lp.coeFn_smul ζ f)
  have all_steps (k : ℕ) : ∀ᵐ x ∂(μ:Measure Path), f (shift^[k] x)=ζ^k*f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      filter_upwards [ih,(pres.iterate k).quasiMeasurePreserving.ae step] with x hx h1
      rw [Function.iterate_succ_apply',h1,hx,pow_succ',mul_assoc]
  let A := (f : Path→ℂ) ⁻¹' ({0}:Set ℂ)ᶜ
  have mA : MeasurableSet A := mf (measurableSet_singleton 0).compl
  have mass : (μ:Measure Path).real A ≠ 0 := by
    intro eq
    apply nz;apply Lp.eq_zero_iff_ae_eq_zero.mpr
    rw [Filter.EventuallyEq,ae_iff]
    exact (measureReal_eq_zero_iff (measure_ne_top (μ:Measure Path) A)).mp eq
  obtain ⟨i,hi⟩ : ∃ i : Fin S.p,(phaseMeasure S i).real A ≠ 0 := by
    by_contra! h
    apply mass;rw [S.average _ mA];change (∑ i,(phaseMeasure S i).real A) / S.p=0;simp [h]
  let ν := phaseMeasure S i
  letI := phase_prob S i
  apply unit_eigenvalue_of_returns ν (shift^[S.p]) f mf ((measureReal_ne_zero_iff (measure_ne_top ν A)).mp hi)
    (ζ^S.p) (by rw [norm_pow,unit,one_pow])
  · intro j
    rw [←Function.iterate_mul,←pow_mul]
    exact (Measure.ae_le_iff_absolutelyContinuous.mpr cond_absolutelyContinuous) (all_steps (S.p*j))
  · intro B mB hB
    have lim := mixing S i mB mB
    have ret := lim.eventually_const_lt (mul_pos hB hB)
    simpa only [←Function.iterate_mul] using ret

/-- The modulus of an eigenfunction is constant almost everywhere in the ergodic
original source law. -/
theorem constant_modulus (μ : ProbabilityMeasure Path) (erg : Ergodic shift μ) (ζ : ℂ)
    (unit : ‖ζ‖ = 1) (f : Lp ℂ 2 (μ:Measure Path))
    (eigen : Lp.compMeasurePreserving shift erg.toMeasurePreserving f = ζ • f) :
    ∃ c : ℝ, ∀ᵐ x ∂(μ:Measure Path), ‖f x‖=c := by
  have E := Lp.coeFn_compMeasurePreserving f erg.toMeasurePreserving
  rw [eigen] at E
  have step := E.symm.trans (Lp.coeFn_smul ζ f)
  apply erg.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable f).norm
  filter_upwards [step] with x hx
  change ‖f (shift x)‖=‖f x‖
  change f (shift x) = ζ * f x at hx
  rw [hx,norm_mul,unit,one_mul]

/-- Every eigenspace at a unit frequency is at most one-dimensional: any
other eigenfunction is a scalar multiple of a chosen nonzero one. -/
theorem eigen_simple (μ : ProbabilityMeasure Path) (erg : Ergodic shift μ) (ζ : ℂ)
    (unit : ‖ζ‖=1) (f g : Lp ℂ 2 (μ:Measure Path)) (gn : g≠0)
    (ef : Lp.compMeasurePreserving shift erg.toMeasurePreserving f=ζ • f)
    (eg : Lp.compMeasurePreserving shift erg.toMeasurePreserving g=ζ • g) : ∃ c : ℂ,f=c • g := by
  have ln : ζ≠0 := by intro h;simp [h] at unit
  obtain ⟨r,hr⟩ := constant_modulus μ erg ζ unit g eg
  have rn : r≠0 := by
    rintro rfl;apply gn;apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [hr] with x hx using norm_eq_zero.mp hx
  have almost : ∀ᵐ x ∂(μ:Measure Path),g x≠0 := by
    filter_upwards [hr] with x hx;intro hz;apply rn;simpa [hz] using hx.symm
  have eqStep (v : Lp ℂ 2 (μ:Measure Path)) (e : Lp.compMeasurePreserving shift erg.toMeasurePreserving v=ζ • v) :
      ∀ᵐ x ∂(μ:Measure Path),v (shift x)=ζ*v x := by
    have E := Lp.coeFn_compMeasurePreserving v erg.toMeasurePreserving
    rw [e] at E;exact E.symm.trans (Lp.coeFn_smul ζ v)
  let q (x : Path) := f x / g x
  have mq : Measurable q := (Lp.stronglyMeasurable f).measurable.div (Lp.stronglyMeasurable g).measurable
  have inv : q ∘ shift =ᵐ[(μ:Measure Path)] q := by
    filter_upwards [eqStep f ef,eqStep g eg] with x h k
    change f (shift x) / g (shift x)=f x / g x
    rw [h,k,mul_div_mul_left _ _ ln]
  obtain ⟨c,hc⟩ := erg.ae_eq_const_of_ae_eq_comp_ae mq.aestronglyMeasurable inv
  refine ⟨c,Lp.ext ?_⟩
  filter_upwards [hc,almost,Lp.coeFn_smul c g] with x h hn hs
  change f x / g x = c at h
  exact ((div_eq_iff hn).mp h).trans hs.symm


/-- The unit circle point spectrum of the one-step Koopman operator consists
exactly of the `p`-th roots, for the same phase count as the original process. -/
theorem eigen_iff (μ : ProbabilityMeasure Path) (pres : MeasurePreserving shift μ μ)
    {s : ℕ} (S : Phases μ s) (ζ : ℂ) (unit : ‖ζ‖=1) :
    (∃ f : Lp ℂ 2 (μ:Measure Path),f≠0 ∧ Lp.compMeasurePreserving shift pres f=ζ • f) ↔ ζ^S.p=1 :=
  ⟨fun ⟨f,nz,e⟩ => root_of_eigen μ pres S ζ unit f nz e,eigen_of_root μ pres S ζ unit⟩

/-- From the original stationary ergodic binary path measure and its finite
Hankel-rank bound alone, recover the simultaneous cyclic decomposition and
precise list of its complex unit frequencies. -/
theorem exists_spectrum (μ : ProbabilityMeasure Path) (erg : Ergodic shift μ) (s : ℕ)
    (rank : (PathResults.matrix μ).cRank ≤ s) : ∃ S : Phases μ s, ∀ ζ : ℂ, ‖ζ‖=1 →
    ((∃ f : Lp ℂ 2 (μ:Measure Path), f≠0 ∧
      Lp.compMeasurePreserving shift erg.toMeasurePreserving f=ζ • f) ↔ ζ^S.p=1) := by
  obtain ⟨S⟩ := SpectralPhases.exists_phases μ erg s rank
  exact ⟨S,eigen_iff μ erg.toMeasurePreserving S⟩

end
end BDC.KoopmanPhases
