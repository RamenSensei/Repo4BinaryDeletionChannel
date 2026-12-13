import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Return times of positive-measure level-set neighborhoods exclude nontrivial
complex unit eigenvalues in a mixing component. -/
namespace BDC.KoopmanPhases
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

/-- A nonzero measurable eigenfunction of a strongly mixing system, for a
unit modulus eigenvalue, has eigenvalue one. Only same-event return probabilities
are needed. `iter` states the eigen-equation under each iterate of `T`. -/
theorem unit_eigenvalue_of_returns {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (T : Ω→Ω) (F : Ω→ℂ) (mf : Measurable F)
    (nz : ν (F ⁻¹' ({0}:Set ℂ)ᶜ) ≠ 0) (z : ℂ) (unit : ‖z‖=1)
    (iter : ∀ n : ℕ, ∀ᵐ x ∂ν, F (T^[n] x)=z^n*F x)
    (returns : ∀ A : Set Ω, MeasurableSet A → 0<ν.real A →
      ∀ᶠ n : ℕ in atTop, 0<ν.real (A ∩ T^[n] ⁻¹' A)) : z=1 := by
  have ppos : 0 < (ν.map F) ({0}:Set ℂ)ᶜ := by
    rw [Measure.map_apply mf (measurableSet_singleton 0).compl];exact pos_iff_ne_zero.mpr nz
  obtain ⟨w,hw,sw⟩ := (ν.map F).nonempty_inter_support_of_pos ppos
  have wn : w≠0 := hw
  by_contra zn
  have sep : 0 < dist (z*w) w := dist_pos.mpr (by intro h;exact zn (mul_right_cancel₀ wn (h.trans (one_mul w).symm)))
  let r := dist (z*w) w / 8
  have rp : 0 < r := by dsimp [r];linarith
  let A := F ⁻¹' Metric.ball w r
  have mA : MeasurableSet A := mf Metric.isOpen_ball.measurableSet
  have posA : 0<ν.real A := by
    have hb := (Measure.mem_support_iff_forall _).mp sw (Metric.ball w r) (Metric.ball_mem_nhds _ rp)
    rw [Measure.map_apply mf Metric.isOpen_ball.measurableSet] at hb
    exact lt_of_le_of_ne measureReal_nonneg (Ne.symm ((measureReal_ne_zero_iff (measure_ne_top ν A)).mpr hb.ne'))
  have orbit : ∀ᶠ n : ℕ in atTop, dist (z^n*w) w < 2*r := by
    filter_upwards [returns A mA posA] with n hn
    have freq : ∃ᵐ x ∂ν, x ∈ A ∩ T^[n] ⁻¹' A := frequently_ae_mem_iff.mpr ((measureReal_ne_zero_iff (measure_ne_top ν _)).mp hn.ne')
    obtain ⟨x, ⟨hx,hy⟩,eq⟩ := (freq.and_eventually (iter n)).exists
    change dist (F x) w < r at hx
    change dist (F (T^[n] x)) w < r at hy
    rw [eq] at hy
    have isom : dist (z^n*w) (z^n*F x) = dist (F x) w := by
      rw [dist_comm,dist_eq_norm,dist_eq_norm,←mul_sub,norm_mul,norm_pow,unit,one_pow,one_mul]
    linarith [dist_triangle (z^n*w) (z^n*F x) w]
  obtain ⟨n,hs⟩ := eventually_atTop.mp orbit
  have one := hs n le_rfl
  have two := hs (n+1) (Nat.le_succ n)
  have isom : dist (z*w) (z^(n+1)*w) = dist (z^n*w) w := by
    rw [pow_succ',mul_assoc,dist_comm,dist_eq_norm,dist_eq_norm,←mul_sub,norm_mul,unit,one_mul]
  have tri := dist_triangle (z*w) (z^(n+1)*w) w
  dsimp [r] at one two
  linarith

end
end BDC.KoopmanPhases
