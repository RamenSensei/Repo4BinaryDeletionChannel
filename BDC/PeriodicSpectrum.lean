import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp

/-! A finite real matrix with geometrically convergent powers on multiples
of p and an independent rotating system of p rows has exactly the pth roots
of unity as its complex peripheral spectrum. -/
namespace BDC.PeriodicSpectrum
open Matrix Filter Set
open scoped BigOperators Topology
noncomputable section

def complexify {r : ℕ} (T : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  Complex.ofRealHom.mapMatrix T

theorem mem_iff_left {r : ℕ} (T : Matrix (Fin r) (Fin r) ℂ) (z : ℂ) :
    z∈spectrum ℂ T ↔ ∃ x : Fin r→ℂ, x≠0 ∧ vecMul x T=z • x := by
  let D := algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) z - T
  have act (x : Fin r→ℂ) : vecMul x D=z • x-vecMul x T := by
    dsimp only [D];rw [Matrix.vecMul_sub,Algebra.algebraMap_eq_smul_one,Matrix.vecMul_smul,Matrix.vecMul_one]
  rw [spectrum.mem_iff,←Matrix.vecMul_injective_iff_isUnit]
  change ¬Function.Injective (fun x=>vecMul x D) ↔ _
  constructor
  · intro hn
    obtain ⟨x,y,eq,ne⟩ := Function.not_injective_iff.mp hn
    refine ⟨x-y,sub_ne_zero.mpr ne,?_⟩
    exact (sub_eq_zero.mp ((act (x-y)).symm.trans (by rw [Matrix.sub_vecMul,eq,sub_self]))).symm
  · rintro ⟨x,ne,h⟩ inj
    apply ne;apply inj
    change vecMul x D=vecMul 0 D
    rw [act,h,sub_self,zero_vecMul]

theorem root_of_geometric {r p : ℕ} (T : Matrix (Fin r) (Fin r) ℝ) (L : Matrix (Fin r) (Fin r) ℝ)
    {C ρ : ℝ} (hρ : 0≤ρ) (rlt : ρ<1)
    (bound : ∀ j : ℕ, ∀ i k, |(T^(p*j)) i k-L i k|≤C*ρ^j)
    (z : ℂ) (un : ‖z‖=1) (spec : z∈spectrum ℂ (complexify T)) : z^p=1 := by
  let N := complexify T
  obtain ⟨v,vn,eig⟩ := (mem_iff_left N z).mp spec
  have powers (n : ℕ) : vecMul v (N^n)=z^n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,←vecMul_vecMul,ih,smul_vecMul,eig,smul_smul]
  obtain ⟨k,vk⟩ : ∃ k,v k≠0 := by simpa [funext_iff] using vn
  have e (i : Fin r) : Tendsto (fun j : ℕ => (N^(p*j)) i k) atTop (𝓝 ((L i k:ℝ):ℂ)) := by
    have rlim : Tendsto (fun j : ℕ=>(T^(p*j)) i k) atTop (𝓝 (L i k)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [Real.dist_eq,mul_zero] using squeeze_zero (fun j=>abs_nonneg _) (fun j=>bound j i k)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ rlt).const_mul C)
    have cast := Complex.continuous_ofReal.continuousAt.tendsto.comp rlim
    unfold N complexify; simp only [←map_pow];exact cast
  let a := ∑ i,v i*(L i k:ℂ)
  have scalar : Tendsto (fun j : ℕ=>z^(p*j)*v k) atTop (𝓝 a) := by
    have eq (j : ℕ) : z^(p*j)*v k=∑ i,v i*(N^(p*j)) i k := (congrFun (powers (p*j)) k).symm
    simp_rw [eq]
    exact tendsto_finsetSum _ (fun i _=>(e i).const_mul _)
  have nz : a≠0 := by
    have const : (fun j : ℕ=>‖z^(p*j)*v k‖)=(fun _=>‖v k‖) := by funext j;rw [norm_mul,norm_pow,un,one_pow,one_mul]
    have w := scalar.norm
    rw [const] at w
    have h := tendsto_nhds_unique w (tendsto_const_nhds : Tendsto (fun _ : ℕ=>‖v k‖) atTop (𝓝 ‖v k‖))
    exact fun az=>vk (norm_eq_zero.mp (by simpa [az] using h.symm))
  have shifted : Tendsto (fun j : ℕ=>z^p*(z^(p*j)*v k)) atTop (𝓝 a) := by
    have h := (tendsto_add_atTop_iff_nat 1).2 scalar
    simpa only [Nat.mul_add,Nat.mul_one,pow_add,mul_assoc,mul_left_comm,mul_comm] using h
  have id := tendsto_nhds_unique shifted (scalar.const_mul (z^p))
  exact (mul_right_cancel₀ nz (by simpa using id.symm : z^p*a=1*a))

theorem mem_of_rotating {r p : ℕ} (pp : 0<p) (T : Matrix (Fin r) (Fin r) ℝ)
    (row : Fin p→Fin r→ℝ) (ind : LinearIndependent ℝ row)
    (step : ∀ i,vecMul (row i) T=row ⟨(i.val+1)%p,Nat.mod_lt _ pp⟩)
    (z : ℂ) (eq : z^p=1) : z∈spectrum ℂ (complexify T) := by
  letI : NeZero p := ⟨pp.ne'⟩
  let b (i : Fin p) (k : Fin r) : ℂ := row i k
  let c (i : Fin p) := z⁻¹^i.val
  let v : Fin r→ℂ := ∑ i,c i • b i
  have zn : z≠0 := by intro h;simpa [h,zero_pow pp.ne'] using eq
  have next (i : Fin p) : (finRotate p i).val=(i.val+1)%p := by
    rw [finRotate_apply];simp [Fin.add_def,Fin.val_one',Nat.add_mod_mod]
  have cyclic (i : Fin p) : vecMul (b i) (complexify T)=b (finRotate p i) := by
    funext k
    have h := RingHom.map_vecMul Complex.ofRealHom T (row i) k
    change _ = (row (finRotate p i) k:ℂ)
    rw [←show (Complex.ofRealHom ((row i ᵥ* T) k))=vecMul (b i) (complexify T) k from h,step]
    rw [show (⟨(i.val+1)%p,Nat.mod_lt _ pp⟩:Fin p)=finRotate p i from Fin.ext (next i).symm];rfl
  have coeff (i : Fin p) : z*c (finRotate p i)=c i := by
    dsimp only [c];rw [next,←pow_eq_pow_mod _ (show (z⁻¹)^p=1 by rw [inv_pow,eq,inv_one]),pow_succ]
    field_simp
  have non : v≠0 := by
    intro zero
    have h : ∑ i,(c i).re • row i=0 := by
      funext k;have h := congrArg Complex.re (congrFun zero k)
      simpa only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Complex.re_sum,b,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Pi.zero_apply,Complex.zero_re] using h
    have zero := Fintype.linearIndependent_iff.mp ind _ h (0:Fin p)
    simpa [c] using zero
  refine (mem_iff_left _ _).mpr ⟨v,non,?_⟩
  dsimp only [v];rw [Matrix.sum_vecMul,Finset.smul_sum]
  simp only [smul_vecMul,cyclic,smul_smul]
  rw [←Equiv.sum_comp (finRotate p) (fun i=> (z*c i) • b i)]
  simp only [coeff]
end
end BDC.PeriodicSpectrum
