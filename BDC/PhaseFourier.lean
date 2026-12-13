import BDC.PhaseMatrixSpectrum
import BDC.KoopmanFourier
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Fourier–Cesàro spectral projectors of the genuine finite-rank total
matrix and the corresponding unshifted past/future cylinder sandwiches. -/
namespace BDC.PhaseFourier
open BDC.Cylinders BDC.HiddenMarkov BDC.SpectralPhases BDC.PhaseMatrixPowers
open BDC.PeriodicSpectrum Matrix Submodule Set MeasureTheory Filter Finset
open scoped BigOperators Topology
noncomputable section

abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

def averaged {r : ℕ} (T : Mat r) (z : ℂ) (n : ℕ) : Mat r :=
  (n:ℝ)⁻¹ • ∑ j ∈ range n, (z⁻¹)^j • T^j

/-- The residue formula, including the zero projector away from the pth roots. -/
def projection {r : ℕ} (T L : Mat r) (p : ℕ) (z : ℂ) : Mat r :=
  if z^p=1 then averaged T z p * L else 0

private def blockAvg {r : ℕ} (U : Mat r) (p n : ℕ) : Mat r :=
  (n:ℝ)⁻¹ • ∑ j ∈ range n,U^(p*j)

private theorem regroup {r : ℕ} (U : Mat r) (p n : ℕ) :
    ∑ k ∈ range (p*n),U^k=(∑ t ∈ range p,U^t)*(∑ j ∈ range n,U^(p*j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ,mul_add,Finset.sum_mul]
    congr 1;rw [Finset.sum_mul];apply sum_congr rfl;intro t _
    rw [Nat.add_comm,pow_add]

private theorem regroup_avg {r : ℕ} (T : Mat r) (z : ℂ) (p n : ℕ) :
    averaged T z (p*n)=averaged T z p * blockAvg (z⁻¹ • T) p n := by
  simp only [averaged,blockAvg,←smul_pow,regroup,Nat.cast_mul,_root_.mul_inv_rev,smul_mul_assoc,mul_smul_comm,smul_smul]

private theorem cesaro_matrix {r : ℕ} {u : ℕ→Mat r} {l : Mat r}
    (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • ∑ j ∈ range n,u j) atTop (𝓝 l) := by
  apply tendsto_pi_nhds.mpr;intro i
  apply tendsto_pi_nhds.mpr;intro k
  have H := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) k).cesaro_smul
  simpa only [Matrix.smul_apply,Matrix.sum_apply] using H

private theorem characters (a : ℂ) (unit : ‖a‖=1) (ne : a≠1) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • ∑ j ∈ range n,a^j) atTop (𝓝 0) := by
  have den := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have bd (n : ℕ) : ‖∑ j ∈ range n,a^j‖ ≤ 2/‖a-1‖ := by
    apply (le_div_iff₀ den).mpr
    rw [←norm_mul,geom_sum_mul]
    simpa [norm_pow,unit,one_add_one_eq_two] using (norm_sub_le (a^n) 1)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _=>norm_nonneg _) (fun n=>?_) (tendsto_const_div_atTop_nhds_zero_nat (2/‖a-1‖))
  rw [norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (bd n) (by positivity)

private theorem weighted_blocks {r : ℕ} {T L : Mat r} {p : ℕ} {z : ℂ} (unit : ‖z‖=1)
    (lim : Tendsto (fun n : ℕ=>T^(p*n)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ=>blockAvg (z⁻¹ • T) p n) atTop (𝓝 (if z^p=1 then L else 0)) := by
  let a := (z⁻¹)^p
  have un : ‖a‖=1 := by simp [a,norm_pow,norm_inv,unit]
  have term (j : ℕ) : (z⁻¹ • T)^(p*j)=a^j • T^(p*j) := by rw [smul_pow,pow_mul]
  by_cases root : z^p=1
  · have eq : a=1 := by simp [a,inv_pow,root]
    simpa only [blockAvg,term,eq,one_pow,one_smul,if_pos root] using cesaro_matrix lim
  · have ne : a≠1 := by simpa [a,inv_pow] using root
    rw [if_neg root]
    have err : Tendsto (fun j : ℕ=>a^j • (T^(p*j)-L)) atTop (𝓝 (0:Mat r)) := by
      apply tendsto_pi_nhds.mpr;intro i
      apply tendsto_pi_nhds.mpr;intro k
      have h := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim i) k).sub_const (L i k)
      rw [sub_self] at h
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [Matrix.smul_apply,Matrix.sub_apply,norm_smul,norm_pow,un,one_pow,one_mul,norm_zero] using h.norm
    have noise := cesaro_matrix err
    have constant := (characters a un ne).smul_const L
    rw [zero_smul] at constant
    have both := noise.add constant
    rw [zero_add] at both
    apply both.congr
    intro n
    change (n:ℝ)⁻¹ • (∑ j ∈ range n, a^j • (T^(p*j)-L)) + ((n:ℝ)⁻¹ • ∑ j ∈ range n,a^j) • L = _
    simp only [blockAvg,term,smul_assoc,Finset.sum_smul,←smul_add,←Finset.sum_add_distrib,smul_sub,sub_add_cancel]

private theorem matrix_limit {r p : ℕ} (T L : Matrix (Fin r) (Fin r) ℝ)
    {C ρ : ℝ} (hn : 0≤ρ) (hr : ρ<1)
    (bd : ∀ j : ℕ, ∀ i k, |(T^(p*j)) i k-L i k|≤C*ρ^j) :
    Tendsto (fun j : ℕ=>(complexify T)^(p*j)) atTop (𝓝 (complexify L)) := by
  have decay : Tendsto (fun j : ℕ=>C*ρ^j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hn hr).const_mul C
  apply tendsto_pi_nhds.mpr;intro i
  apply tendsto_pi_nhds.mpr;intro k
  have each : Tendsto (fun j : ℕ=>(T^(p*j)) i k) atTop (𝓝 (L i k)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    exact squeeze_zero (fun j=>abs_nonneg _) (fun j=>bd j i k) decay
  unfold complexify;simp only [←map_pow]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp each

private theorem fixed {r p : ℕ} (T L : Mat r) (z : ℂ) (h : T^p*L=L) (root : z^p=1) :
    (z⁻¹ • T)*projection T L p z=projection T L p z := by
  let B := z⁻¹ • T
  have per : B^p*L=L := by simp only [B,smul_pow,inv_pow,root,inv_one,one_smul,h]
  have d := congrArg (·*L) (mul_geom_sum B p)
  simp only [←mul_assoc,sub_mul,one_mul,per,sub_self] at d
  have b : B*((∑ j ∈ range p,B^j)*L)=(∑ j ∈ range p,B^j)*L := by
    rw [←mul_assoc];exact sub_eq_zero.mp d
  simp only [projection,if_pos root,averaged,←smul_pow,smul_mul_assoc,mul_smul_comm]
  apply congrArg ((p:ℝ)⁻¹ • ·)
  simpa only [B,smul_mul_assoc] using b

/-- Every unit multiplier has a matrix Fourier limit. For a root it is the
residue projector, and every other unit multiplier gives zero. -/
theorem fourier {r p : ℕ} (pp : 0<p) (T L : Mat r)
    (lim : Tendsto (fun n : ℕ=>T^(p*n)) atTop (𝓝 L)) (per : T^p*L=L)
    (z : ℂ) (unit : ‖z‖=1) :
    let F := projection T L p z
    Tendsto (fun n : ℕ=>averaged T z (p*n)) atTop (𝓝 F) ∧ F*F=F ∧ T*F=z • F := by
  let F := projection T L p z
  have conv : Tendsto (fun n : ℕ=>averaged T z (p*n)) atTop (𝓝 F) := by
    simp only [regroup_avg]
    have b := (weighted_blocks unit lim).const_mul (averaged T z p)
    by_cases root : z^p=1 <;> simpa [F,projection,root] using b
  refine ⟨conv,?_,?_⟩
  all_goals by_cases root : z^p=1
  · have step := fixed T L z per root
    have stable (n : ℕ) : (z⁻¹ • T)^n*F=F := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ',mul_assoc,ih];exact step
    have avg (n : ℕ) (pos : 0<n) : averaged T z n*F=F := by
      rw [averaged,smul_mul_assoc,Finset.sum_mul]
      simp only [←smul_pow,stable,Finset.sum_const,Finset.card_range,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr pos.ne' : (n:ℝ)≠0),one_smul]
    apply tendsto_nhds_unique (conv.mul_const F)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (avg _ (Nat.mul_pos pp hn)).symm
  · simp [projection,root]
  · have nz : z≠0 := by intro h;simp [h] at unit
    have step := congrArg (z • ·) (fixed T L z per root)
    simpa only [smul_mul_assoc,smul_smul,mul_inv_cancel₀ nz,one_smul] using step
  · simp [projection,root]

def sandwich {r : ℕ} (a b : Fin r→ℝ) (M : Mat r) :=
  dotProduct (fun i=>(a i:ℂ)) (M.mulVec fun i=>(b i:ℂ))

private theorem sandwich_real {r : ℕ} (a b : Fin r→ℝ) (T : Matrix (Fin r) (Fin r) ℝ) (n : ℕ) :
    sandwich a b ((complexify T)^n)=((dotProduct a ((T^n).mulVec b):ℝ):ℂ) := by
  unfold sandwich complexify;rw [←map_pow]
  simp [dotProduct,Matrix.mulVec,Matrix.map_apply]

private theorem sandwich_average {r : ℕ} (a b : Fin r→ℝ) (T : Matrix (Fin r) (Fin r) ℝ)
    (z : ℂ) (n : ℕ) :
    sandwich a b (averaged (complexify T) z n)=(n:ℂ)⁻¹*∑ j ∈ range n, z⁻¹^j*((dotProduct a ((T^j).mulVec b):ℝ):ℂ) := by
  have sums (s : Finset ℕ) (g : ℕ→Mat r) :
      sandwich a b (∑ j ∈ s,g j)=∑ j ∈ s,sandwich a b (g j) := by
    simp only [sandwich,Matrix.sum_mulVec,dotProduct_sum]
  have scal (x : ℂ) (M : Mat r) : sandwich a b (x • M)=x*sandwich a b M := by
    simp only [sandwich,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  have outer (x : ℝ) (M : Mat r) : sandwich a b (x • M)=(x:ℂ)*sandwich a b M := by
    simp only [sandwich,Matrix.smul_mulVec,dotProduct_smul,Complex.real_smul]
  simp only [averaged,outer,sums,scal,sandwich_real,Complex.ofReal_inv,Complex.ofReal_natCast]

/-- On the supplied clock and minimal matrix realization, every unit
frequency has an idempotent Fourier projector. Its word sandwich equals
the inner product against the orthogonal Koopman eigenspace projector.
The stated scalar limit runs over every sample-window length. -/
theorem of_phases {μ : ProbabilityMeasure TwoSided.Path}
    (pres : MeasurePreserving TwoSided.shift μ μ) {s : ℕ} (S : Phases μ s)
    (rk : (PathResults.matrix μ).cRank≤s) {r : ℕ} (α β : Fin r→ℝ)
    (A : Bool → Matrix (Fin r) (Fin r) ℝ)
    (repr : ∀ w,mass (PathResults.law μ) w=dotProduct α ((matrixWord A w).mulVec β))
    (reach : span ℝ (range (fun v => (matrixWord A v).mulVec β))=⊤)
    (see : ∀ f, (∀ u, dotProduct α ((matrixWord A u).mulVec f)=0) → f=0) :
    ∃ L : Matrix (Fin r) (Fin r) ℝ, ∀ z : ℂ, ‖z‖=1 →
      let T := complexify (total A)
      let F := projection T (complexify L) S.p z
      Tendsto (fun n : ℕ=>averaged T z (S.p*n)) atTop (𝓝 F) ∧ F*F=F ∧ T*F=z • F ∧
      ∀ u v : Word,
        let a := vecMul α (matrixWord A u)
        let b := (matrixWord A v).mulVec β
        Tendsto (fun n : ℕ=>(n:ℂ)⁻¹*∑ j ∈ range n,z⁻¹^j*((dotProduct a (((total A)^j).mulVec b):ℝ):ℂ))
          atTop (𝓝 (sandwich a b F)) ∧
        sandwich a b F = inner ℂ
          (KoopmanFourier.ind μ _ (ExteriorAtoms.measurable_word (-(u.length:ℤ)) u))
          (KoopmanFourier.projection pres z (KoopmanFourier.ind μ _ (ExteriorAtoms.measurable_word 0 v))) := by
  obtain ⟨L,C,_,_,per,_,bd⟩ := (PhaseMatrixSpectrum.characterize pres S rk α β A repr reach see).2
  refine ⟨L,fun z hz=>?_⟩
  let T := complexify (total A)
  let F := projection T (complexify L) S.p z
  have fix : T^S.p*complexify L=complexify L := by
    unfold T complexify;rw [←map_pow,←map_mul,per]
  obtain ⟨conv,id,eig⟩ := fourier S.positive T (complexify L) (matrix_limit _ _ S.decay.1.le S.decay.2 bd) fix z hz
  refine ⟨conv,id,eig,fun u v=>?_⟩
  let a := vecMul α (matrixWord A u)
  let b := (matrixWord A v).mulVec β
  have cont : Continuous (sandwich a b) := by
    unfold sandwich
    exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have scalar := cont.continuousAt.tendsto.comp conv
  let coeff (n : ℕ) := (n:ℂ)⁻¹ * ∑ j ∈ range n,z⁻¹^j*((dotProduct a (((total A)^j).mulVec b):ℝ):ℂ)
  have subseq : Tendsto (fun n : ℕ=>coeff (S.p*n)) atTop (𝓝 (sandwich a b F)) := by
    simpa only [Function.comp_def,T,F,coeff,←sandwich_average] using scalar
  have grow : Tendsto (fun n : ℕ=>S.p*n) atTop atTop := by
    apply tendsto_atTop.mpr;intro d
    filter_upwards [eventually_ge_atTop d] with n hn
    exact hn.trans (Nat.le_mul_of_pos_left n S.positive)
  have orth := KoopmanFourier.sandwich μ pres z hz α β A repr u v
  have equal := tendsto_nhds_unique subseq (orth.comp grow)
  exact ⟨equal.symm ▸ orth,equal⟩

end
end BDC.PhaseFourier
