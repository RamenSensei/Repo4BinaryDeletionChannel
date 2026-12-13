import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-! TIT §VII.C. The two symbol families have the same closed unital operator
algebra. An explicit path of ambient invertibles proves the inverse belongs
to the retained algebra, even at deletion probabilities arbitrarily close to one. -/
namespace BDC.Resolvent

open Set Filter
open scoped Topology
noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private theorem isUnit_path (S : Subalgebra ℝ A) (closed : IsClosed (S : Set A))
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (g : X → S) (cg : Continuous g)
    (ambient : ∀ t, IsUnit ((g t : S) : A)) (seed : ∃ t, IsUnit (g t)) : ∀ t, IsUnit (g t) := by
  let W := {t | IsUnit (g t)}
  have : IsClosed (S : Set A) := closed
  have : CompleteSpace S := closed.completeSpace_coe
  have op : IsOpen W := Units.isOpen.preimage cg
  have cl : IsClosed W := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have nonemptyFilter := mem_closure_iff_nhdsWithin_neBot.mp ht
    apply Subalgebra.isUnit_of_isUnit_val_of_eventually S (ambient t)
      (l := Filter.map g (𝓝[W] t))
    · exact cg.continuousAt.continuousWithinAt.tendsto
    · exact Filter.eventually_map.mpr self_mem_nhdsWithin
    · exact nonemptyFilter.map g
  have eq := IsClopen.eq_univ ⟨cl,op⟩ seed
  exact fun t => (show t ∈ W from eq ▸ Set.mem_univ _)

omit [CompleteSpace A] in
private theorem inv_mem_of_isUnit (S : Subalgebra ℝ A) (u : Aˣ) (hu : (u : A) ∈ S)
    (subunit : IsUnit (⟨u,hu⟩ : S)) : (↑u⁻¹ : A) ∈ S := by
  obtain ⟨v,hv⟩ := subunit
  have eq : Units.map S.val.toMonoidHom v = u := Units.ext (congrArg Subtype.val hv)
  rw [← eq]
  exact ((↑v⁻¹ : S)).property

/-- The suffix-skip resolvent, before multiplying by the probability of retention. -/
def skipUnit (D : A) (hD : ‖D‖ < 1) : Aˣ := (Units.oneSub D hD)⁻¹

/-- If D times its resolvent belongs to a closed algebra, the inverse of that
resolvent belongs as well. This does not impose a small norm condition on D times
its resolvent. -/
theorem inverse_skip_mem (S : Subalgebra ℝ A) (closed : IsClosed (S : Set A))
    (D : A) (hD : ‖D‖ < 1) (inc : D * (skipUnit D hD : A) ∈ S) :
    (↑(skipUnit D hD)⁻¹ : A) ∈ S := by
  let U := skipUnit D hD
  have inverseU : (↑U⁻¹ : A) = 1 - D := by simp [U,skipUnit,Units.oneSub]
  have inverseEq : (1 - D) * (U : A) = 1 := by rw [← inverseU]; simp
  have hU : (U : A) = 1 + D * (U : A) := by
    rw [sub_mul, one_mul] at inverseEq
    exact (sub_eq_iff_eq_add).mp inverseEq
  let g (t : Icc (0 : ℝ) 1) : S := 1 + (t : ℝ) • (⟨D * (U : A), inc⟩ : S)
  have cg : Continuous g := continuous_const.add (continuous_subtype_val.smul continuous_const)
  have ambient (t : Icc (0 : ℝ) 1) : IsUnit ((g t : S) : A) := by
    have normSmall : ‖(1 - (t : ℝ)) • D‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.property.1])).trans_lt hD
    have factor : ((g t : S) : A) = (1 - (1 - (t : ℝ)) • D) * (U : A) := by
      change 1 + (t : ℝ) • (D * (U : A)) = _
      rw [sub_mul, one_mul, smul_mul_assoc, sub_smul, one_smul]
      conv_rhs => lhs; rw [hU]
      abel
    exact factor ▸ (isUnit_one_sub_of_norm_lt_one normSmall).mul U.isUnit
  have every := isUnit_path S closed g cg ambient
    ⟨⟨0, by simp⟩, by
      change IsUnit (1 + (0 : ℝ) • (⟨D * (U : A), inc⟩ : S))
      rw [zero_smul,add_zero]; exact isUnit_one⟩
  let one : Icc (0 : ℝ) 1 := ⟨1,by simp⟩
  have done := every one
  have memU : (U : A) ∈ S := hU ▸ S.add_mem S.one_mem inc
  apply inv_mem_of_isUnit S U memU
  have eq : g one = (⟨U,memU⟩ : S) := by
    apply Subtype.ext
    change 1 + (1 : ℝ) • (D * (U : A)) = U
    simpa using hU.symm
  exact eq ▸ done

/-- Raw symbol operators `a₀,a₁` and the retained operators `aᵢG`, where
G=(1−d)(1−d(a₀+a₁))⁻¹, generate the same norm-closed unital algebra.
The formulation tests containment in every closed subalgebra. -/
theorem thinning_closed_algebra (d : ℝ) (hd : 0 ≤ d) (hd1 : d < 1)
    (a₀ a₁ : A) (contraction : ‖a₀ + a₁‖ ≤ 1) (S : Subalgebra ℝ A)
    (closed : IsClosed (S : Set A)) :
    let D := d • (a₀ + a₁)
    let hD : ‖D‖ < 1 := by
      dsimp [D]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
      exact (mul_le_of_le_one_right hd contraction).trans_lt hd1
    let G := (1 - d) • (skipUnit D hD : A)
    (a₀ ∈ S ∧ a₁ ∈ S) ↔ (a₀ * G ∈ S ∧ a₁ * G ∈ S) := by
  intro D hD G
  let U := skipUnit D hD
  have hr : 1 - d ≠ 0 := (sub_pos.mpr hd1).ne'
  constructor
  · rintro ⟨h₀,h₁⟩
    have hDS : D ∈ S := S.smul_mem (S.add_mem h₀ h₁) d
    have subU : IsUnit (1 - (⟨D,hDS⟩ : S)) := by
      have : CompleteSpace S := closed.completeSpace_coe
      exact isUnit_one_sub_of_norm_lt_one (show ‖(⟨D,hDS⟩ : S)‖ < 1 from hD)
    have iU : (↑U⁻¹ : A) = 1-D := by simp [U,skipUnit,Units.oneSub]
    have memiU : (↑U⁻¹ : A) ∈ S := iU ▸ S.sub_mem S.one_mem hDS
    have inside : (⟨(↑U⁻¹ : A),memiU⟩ : S) = 1 - ⟨D,hDS⟩ := Subtype.ext iU
    have mU : (U : A) ∈ S := by simpa using inv_mem_of_isUnit S U⁻¹ memiU (inside.symm ▸ subU)
    have mG : G ∈ S := S.smul_mem mU (1-d)
    exact ⟨S.mul_mem h₀ mG, S.mul_mem h₁ mG⟩
  · rintro ⟨h₀,h₁⟩
    have remove (a : A) (ha : a * G ∈ S) : a * (U : A) ∈ S := by
      have h := S.smul_mem ha (1-d)⁻¹
      change (1-d)⁻¹ • (a * ((1-d) • (U : A))) ∈ S at h
      simpa only [mul_smul_comm, smul_smul, inv_mul_cancel₀ hr, one_smul] using h
    have hD' : D * (U : A) ∈ S := by
      change (d • (a₀+a₁)) * (U : A) ∈ S
      rw [smul_mul_assoc, add_mul]
      exact S.smul_mem (S.add_mem (remove _ h₀) (remove _ h₁)) d
    have hm := inverse_skip_mem S closed D hD hD'
    exact ⟨by simpa [mul_assoc, U] using S.mul_mem (remove _ h₀) hm,
           by simpa [mul_assoc, U] using S.mul_mem (remove _ h₁) hm⟩

/-- Left-geometric convention. This version skips before reading each surviving
symbol and applies directly to the recursion used for retained cylinders. -/
theorem thinning_closed_algebra_left (d : ℝ) (hd : 0 ≤ d) (hd1 : d < 1)
    (a₀ a₁ : A) (contraction : ‖a₀ + a₁‖ ≤ 1) (S : Subalgebra ℝ A)
    (closed : IsClosed (S : Set A)) :
    let D := d • (a₀ + a₁)
    let hD : ‖D‖ < 1 := by
      dsimp [D]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
      exact (mul_le_of_le_one_right hd contraction).trans_lt hd1
    let G := (1 - d) • (skipUnit D hD : A)
    (a₀ ∈ S ∧ a₁ ∈ S) ↔ (G * a₀ ∈ S ∧ G * a₁ ∈ S) := by
  intro D hD G
  let U := skipUnit D hD
  have invU : (↑U⁻¹ : A) = 1-D := by simp [U,skipUnit,Units.oneSub]
  have commute : D * (U : A) = (U : A) * D := by
    have e₁ : (1-D) * (U : A) = 1 := by rw [← invU]; simp
    have e₂ : (U : A) * (1-D) = 1 := by rw [← invU]; simp
    simpa [sub_mul,mul_sub] using e₁.trans e₂.symm
  have hr : 1 - d ≠ 0 := (sub_pos.mpr hd1).ne'
  constructor
  · rintro ⟨h₀,h₁⟩
    have hDS : D ∈ S := S.smul_mem (S.add_mem h₀ h₁) d
    have subU : IsUnit (1 - (⟨D,hDS⟩ : S)) := by
      have : CompleteSpace S := closed.completeSpace_coe
      exact isUnit_one_sub_of_norm_lt_one (show ‖(⟨D,hDS⟩ : S)‖ < 1 from hD)
    have memiU : (↑U⁻¹ : A) ∈ S := invU ▸ S.sub_mem S.one_mem hDS
    have inside : (⟨(↑U⁻¹ : A),memiU⟩ : S) = 1 - ⟨D,hDS⟩ := Subtype.ext invU
    have mU : (U : A) ∈ S := by simpa using inv_mem_of_isUnit S U⁻¹ memiU (inside.symm ▸ subU)
    have mG : G ∈ S := S.smul_mem mU (1-d)
    exact ⟨S.mul_mem mG h₀, S.mul_mem mG h₁⟩
  · rintro ⟨h₀,h₁⟩
    have remove (a : A) (ha : G * a ∈ S) : (U : A) * a ∈ S := by
      have h := S.smul_mem ha (1-d)⁻¹
      change (1-d)⁻¹ • (((1-d) • (U : A)) * a) ∈ S at h
      simpa only [smul_mul_assoc,smul_smul,inv_mul_cancel₀ hr,one_smul] using h
    have hD' : D * (U : A) ∈ S := by
      rw [commute]
      change (U : A) * (d • (a₀+a₁)) ∈ S
      rw [mul_smul_comm,mul_add]
      exact S.smul_mem (S.add_mem (remove _ h₀) (remove _ h₁)) d
    have hm := inverse_skip_mem S closed D hD hD'
    exact ⟨by simpa [← mul_assoc, U] using S.mul_mem hm (remove _ h₀),
           by simpa [← mul_assoc, U] using S.mul_mem hm (remove _ h₁)⟩

end
end BDC.Resolvent
