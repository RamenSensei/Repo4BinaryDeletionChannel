import BDC.SpectralPhases
import Mathlib.MeasureTheory.Function.L2Space

/-! Characters of the measurable two-sided phase partition, realized as
nonzero vectors of the complex `L²` Koopman operator. -/
namespace BDC.KoopmanPhases
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section

/-- The character taking the value `ζ ^ i.val` on phase `i` transforms by
`ζ` under the left shift and has norm one almost everywhere. -/
theorem eigen_of_root (μ : ProbabilityMeasure TwoSided.Path)
    (pres : MeasurePreserving TwoSided.shift μ μ) {s : ℕ}
    (S : SpectralPhases.Phases μ s) (ζ : ℂ) (unit : ‖ζ‖ = 1) (root : ζ^S.p = 1) :
    ∃ f : Lp ℂ 2 (μ:Measure TwoSided.Path), f ≠ 0 ∧
      Lp.compMeasurePreserving TwoSided.shift pres f = ζ • f := by
  classical
  let ν : Measure TwoSided.Path := μ
  let F (x : TwoSided.Path) := ∑ i : Fin S.p, (S.event i).indicator (fun _ => ζ^i.val) x
  have at_phase {x : TwoSided.Path} (i : Fin S.p) (hi : x∈S.event i) : F x=ζ^i.val := by
    unfold F
    rw [Finset.sum_eq_single i,Set.indicator_of_mem hi]
    · intro j _ hji
      exact Set.indicator_of_notMem (fun hj => Set.disjoint_left.mp (S.disjoint hji) hj hi) _
    · simp
  have norm_one : ∀ᵐ x ∂ν, ‖F x‖=1 := S.covers.mono fun x ⟨i,hi⟩ => by
    rw [at_phase i hi,norm_pow,unit,one_pow]
  have meas : Measurable F := by
    apply Finset.measurable_fun_sum
    intro i _
    exact measurable_const.indicator (S.measurable i)
  have integrable : MemLp F 2 ν := MemLp.of_bound meas.aestronglyMeasurable 1 (norm_one.mono fun _ hx => hx.le)
  let f := integrable.toLp F
  have valF : ⇑f =ᵐ[ν] F := integrable.coeFn_toLp
  refine ⟨f,?_,?_⟩
  · intro zero
    obtain ⟨x,one,hx,hz⟩ := (norm_one.and (valF.and (Lp.coeFn_zero ℂ 2 ν))).exists
    rw [zero] at hx
    change (0 : Lp ℂ 2 ν) x = 0 at hz
    rw [←hx,hz,norm_zero] at one
    exact zero_ne_one one
  · have rotate := ae_all_iff.mpr (fun i : Fin S.p => (S.rotation i).mono fun _ e => Iff.of_eq e)
    have moved : ∀ᵐ x ∂ν, F (TwoSided.shift x)=ζ*F x := by
      filter_upwards [S.covers,rotate] with x cov rot
      obtain ⟨i,hi⟩ := cov
      rw [at_phase i hi,at_phase _ ((rot i).mp hi)]
      change ζ^((i.val+1)%S.p)=ζ*ζ^i.val
      by_cases last : i.val+1<S.p
      · rw [Nat.mod_eq_of_lt last,pow_succ']
      · have wrap : i.val+1=S.p := by have := i.isLt; omega
        rw [←pow_succ',wrap,Nat.mod_self,pow_zero,root]
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving f pres,Lp.coeFn_smul ζ f,
      pres.quasiMeasurePreserving.tendsto_ae.eventually valF,valF,moved] with x hcomp hsmul hsh hx move
    change f (TwoSided.shift x) = F (TwoSided.shift x) at hsh
    change (Lp.compMeasurePreserving TwoSided.shift pres f) x = f (TwoSided.shift x) at hcomp
    change (ζ • f) x = ζ * f x at hsmul
    rw [hcomp,hsmul,hsh,hx,move]

/-- Finite order already forces the character to lie on the unit circle. -/
theorem eigen_of_pow_eq_one (μ : ProbabilityMeasure TwoSided.Path)
    (pres : MeasurePreserving TwoSided.shift μ μ) {s : ℕ}
    (S : SpectralPhases.Phases μ s) (ζ : ℂ) (root : ζ^S.p = 1) :
    ∃ f : Lp ℂ 2 (μ:Measure TwoSided.Path), f ≠ 0 ∧
      Lp.compMeasurePreserving TwoSided.shift pres f = ζ • f := by
  apply eigen_of_root μ pres S ζ _ root
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) S.positive.ne').mp
  rw [←norm_pow,root,norm_one]

end
end BDC.KoopmanPhases
