import BDC.Resolvent
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-! The complex spectral argument in TIT VII.C for the inverse skip operator.
The operator is an arbitrary element of a unital complex Banach algebra. -/
namespace BDC.DiskResolvent
open Complex Filter spectrum
open scoped Topology ENNReal NNReal
noncomputable section

private theorem factor_norm {d : ℝ} (hd : 0≤d) (hd1 : d<1) {z : ℂ} (hz : 1<‖z‖) :
    ‖1+z*(d:ℂ)‖ < ‖z+(d:ℂ)‖ := by
  have diff : ‖z+(d:ℂ)‖^2 - ‖1+z*(d:ℂ)‖^2 = (1-d^2)*(‖z‖^2-1) := by
    simp [Complex.sq_norm,Complex.normSq_apply]
    ring
  have h := mul_pos (show 0<1-d^2 by nlinarith) (show 0<‖z‖^2-1 by nlinarith)
  nlinarith [norm_nonneg (z+(d:ℂ)),norm_nonneg (1+z*(d:ℂ))]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def denominator (x : A) (hx : ‖x‖≤1) (d : ℝ) (hd : 0≤d) (hd1 : d<1) : Aˣ :=
  Units.oneSub ((d:ℂ) • x) (by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
    exact (mul_le_of_le_one_right hd hx).trans_lt hd1)

def transform (x : A) (hx : ‖x‖≤1) (d : ℝ) (hd : 0≤d) (hd1 : d<1) :=
  (x-(d:ℂ) • (1:A))*(↑(denominator x hx d hd hd1)⁻¹ : A)

theorem disk (x : A) (hx : ‖x‖≤1) (d : ℝ) (hd : 0≤d) (hd1 : d<1) :
    ∀ z ∈ spectrum ℂ (transform x hx d hd hd1), ‖z‖≤1 := by
  intro z hz
  by_contra! h
  have strict := factor_norm hd hd1 h
  let c : ℂ := z+(d:ℂ)
  let t : ℂ := (1+z*(d:ℂ))/c
  have cp : 0<‖c‖ := (norm_nonneg _).trans_lt strict
  have cn : c≠0 := norm_pos_iff.mp cp
  have tn : ‖t‖<1 := by rw [show ‖t‖=‖1+z*(d:ℂ)‖/‖c‖ from norm_div ..,div_lt_one cp];exact strict
  have small : ‖t • x‖<1 := by rw [norm_smul];exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt tn
  let u := denominator x hx d hd hd1
  have U : (u:A)=1-(d:ℂ) • x := rfl
  have ct : c*t=1+z*d := by dsimp [t];field_simp
  have factor : algebraMap ℂ A z - transform x hx d hd hd1 =
      (algebraMap ℂ A c*(1-t • x))*(↑u⁻¹:A) := by
    apply (Units.mul_left_inj u).mp
    change (algebraMap ℂ A z-(x-(d:ℂ) • (1:A))*(↑u⁻¹:A))*(u:A)=
      (algebraMap ℂ A c*(1-t • x))*(↑u⁻¹:A)*(u:A)
    rw [sub_mul,Units.inv_mul_cancel_right,Units.inv_mul_cancel_right]
    change algebraMap ℂ A z*(u:A)-(x-(d:ℂ) • (1:A))=algebraMap ℂ A c*(1-t • x)
    rw [U,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    simp only [mul_sub,mul_one,smul_mul_assoc,one_mul,smul_smul,ct,add_smul,one_smul]
    simp only [c,add_smul]
    abel
  have cu : IsUnit (algebraMap ℂ A c) := cn.isUnit.map _
  exact (spectrum.mem_iff.mp hz) (factor ▸ (cu.mul (isUnit_one_sub_of_norm_lt_one small)).mul u⁻¹.isUnit)

theorem radius [Nontrivial A] (x : A) (hx : ‖x‖≤1) (d : ℝ) (hd : 0≤d) (hd1 : d<1) :
    spectralRadius ℂ (transform x hx d hd hd1) ≤ 1 := by
  obtain ⟨z,hz,eq⟩ := spectrum.exists_nnnorm_eq_spectralRadius (transform x hx d hd hd1)
  rw [←eq]
  exact_mod_cast disk x hx d hd hd1 z hz

open scoped Pointwise Ring

/-- In a complex Banach algebra a spectral radius below one suffices for
absolute convergence of the powers in the original norm. -/
theorem geometric_norm {y : A} (small : spectralRadius ℂ y<1) : Summable (fun j : ℕ=>‖y^j‖) := by
  obtain ⟨r,lt,one⟩ := exists_between small
  have fin : r≠⊤ := ne_top_of_lt (one.trans_le le_top)
  let c:=r.toNNReal
  have co : (c:ℝ≥0∞)=r := ENNReal.coe_toNNReal fin
  have c1 : (c:ℝ)<1 := by exact_mod_cast (show (c:ℝ≥0∞)<1 by rwa [co])
  apply Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one c.coe_nonneg c1)
  rw [Nat.cofinite_eq_atTop]
  have limit := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius y
  filter_upwards [limit.eventually_lt_const lt,eventually_gt_atTop (0:ℕ)] with j low jp
  have pos : (0:ℝ)<j := Nat.cast_pos.mpr jp
  rw [←co] at low
  have bound := ENNReal.rpow_le_rpow low.le pos.le
  rw [←ENNReal.rpow_mul,one_div_mul_cancel pos.ne',ENNReal.rpow_one,ENNReal.rpow_natCast] at bound
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact_mod_cast bound

/-- The geometric inverse as a norm-convergent series, without imposing
a small-norm hypothesis on the transformed operator. -/
theorem geometric_inverse {y : A} (small : spectralRadius ℂ y<1) :
    HasSum (fun j : ℕ=>y^j) (Ring.inverse (1-y)) := by
  have s := (geometric_norm small).of_norm
  let u : Aˣ := ⟨1-y, ∑'j:ℕ,y^j,s.one_sub_mul_tsum_pow,s.tsum_pow_mul_one_sub⟩
  have e : Ring.inverse (1-y)=(∑'j:ℕ,y^j) := Ring.inverse_unit u
  rw [e];exact s.hasSum

theorem neumann [Nontrivial A] (x : A) (hx : ‖x‖≤1) (d : ℝ) (hd : 0≤d) (hd1 : d<1) :
    let S:=transform x hx d hd hd1
    HasSum (fun j : ℕ=>(-(d:ℂ))^j • S^j) (Ring.inverse (1+(d:ℂ) • S)) := by
  let S:=transform x hx d hd hd1
  let y:=(-(d:ℂ)) • S
  have small : spectralRadius ℂ y<1 := by
    obtain ⟨z,hz,eq⟩:=spectrum.exists_nnnorm_eq_spectralRadius y
    change z∈spectrum ℂ ((-(d:ℂ)) • S) at hz
    rw [spectrum.smul_eq_smul _ _ (spectrum.nonempty S)] at hz
    obtain ⟨a,ha,rfl⟩:=hz
    have le:=disk x hx d hd hd1 a ha
    have bd : ‖(-(d:ℂ)) • a‖<1 := by
      rw [norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
      exact (mul_le_of_le_one_right hd le).trans_lt hd1
    rw [←eq];exact_mod_cast bd
  have pw (j : ℕ) : y^j=(-(d:ℂ))^j • S^j := smul_pow .. 
  have sub : 1-y=1+(d:ℂ) • S := by simp [y]
  simpa only [pw,sub] using geometric_inverse small

/-- The survivor-weighted resolvent and its aggregate read operator. -/
def skip (x : A) (hx : ‖x‖≤1) (d : ℝ) (hd : 0≤d) (hd1 : d<1) : A :=
  (1-(d:ℂ)) • (↑(denominator x hx d hd hd1)⁻¹:A)

/-- Both algebraic identities for S₀ and G in TIT VII.C, with the
denominator in the second identity cleared by the positive scalar 1+d. -/
theorem identities (x : A) (hx : ‖x‖≤1) (d : ℝ) (hd : 0≤d) (hd1 : d<1) :
    let G:=skip x hx d hd hd1
    let B:=x*G
    let S:=transform x hx d hd hd1
    (1+(d:ℂ)) • B-(d:ℂ) • (1:A)=S ∧
    (1-(d:ℂ)) • (1:A)+(d:ℂ) • B=G ∧
    (1:A)+(d:ℂ) • S=(1+(d:ℂ)) • G := by
  let u:=denominator x hx d hd hd1
  let G:=skip x hx d hd hd1
  let S:=transform x hx d hd hd1
  have U : (u:A)=1-(d:ℂ) • x := rfl
  have GU : G*(u:A)=(1-(d:ℂ)) • (1:A) := by
    change ((1-(d:ℂ)) • (↑u⁻¹:A))*(u:A)=_
    rw [smul_mul_assoc,u.inv_mul]
  have SU : S*(u:A)=x-(d:ℂ) • (1:A) := by
    change (x-(d:ℂ) • (1:A))*(↑u⁻¹:A)*(u:A)=_
    rw [Units.inv_mul_cancel_right]
  have BU : (x*G)*(u:A)=(1-(d:ℂ)) • x := by rw [mul_assoc,GU,mul_smul_comm,mul_one]
  change ((1+(d:ℂ)) • (x*G)-(d:ℂ) • (1:A)=S) ∧ _ ∧ _
  refine ⟨(Units.mul_left_inj u).mp ?_,(Units.mul_left_inj u).mp ?_,(Units.mul_left_inj u).mp ?_⟩
  · rw [sub_mul,smul_mul_assoc,BU,smul_mul_assoc,one_mul,SU,U]
    simp only [smul_sub,smul_smul,add_smul,one_smul,sub_smul]
    module
  · change ((1-(d:ℂ)) • (1:A)+(d:ℂ) • (x*G))*(u:A)=G*(u:A)
    rw [add_mul,smul_mul_assoc,one_mul,smul_mul_assoc,BU,GU,U]
    simp only [smul_sub,smul_smul,one_smul,sub_smul]
    module
  · change ((1:A)+(d:ℂ) • S)*(u:A)=((1+(d:ℂ)) • G)*(u:A)
    rw [add_mul,one_mul,smul_mul_assoc,SU,smul_mul_assoc,GU,U]
    simp only [smul_sub,smul_smul,add_smul,one_smul,sub_smul]
    module

theorem scalar_disk {d : ℝ} (hd : 0≤d) (hd1 : d<1) {z : ℂ} (hz : ‖z‖≤1) :
    ‖(z-(d:ℂ))/(1-(d:ℂ)*z)‖≤1 := by
  have prod : ‖(d:ℂ)*z‖<1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
    exact (mul_le_of_le_one_right hd hz).trans_lt hd1
  have nz : 1-(d:ℂ)*z≠0 := by
    intro eq
    rw [←sub_eq_zero.mp eq,norm_one] at prod
    exact (lt_irrefl _ prod)
  have delta : ‖1-(d:ℂ)*z‖^2-‖z-(d:ℂ)‖^2=(1-d^2)*(1-‖z‖^2) := by
    simp [Complex.sq_norm,Complex.normSq_apply];ring
  have positive:=mul_nonneg (show 0≤1-d^2 by nlinarith) (show 0≤1-‖z‖^2 by nlinarith [norm_nonneg z])
  rw [norm_div,div_le_one (norm_pos_iff.mpr nz)]
  nlinarith [norm_nonneg (1-(d:ℂ)*z),norm_nonneg (z-(d:ℂ))]

theorem neumann_partial [Nontrivial A] (x : A) (hx : ‖x‖≤1) (d : ℝ) (hd : 0≤d) (hd1 : d<1) :
    let S:=transform x hx d hd hd1
    Tendsto (fun n : ℕ=>∑ j∈Finset.range n,(-(d:ℂ))^j • S^j)
      atTop (𝓝 (Ring.inverse (1+(d:ℂ) • S))) :=
  (neumann x hx d hd hd1).tendsto_sum_nat

end
end BDC.DiskResolvent
