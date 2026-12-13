import BDC.Packing
import BDC.Subadditivity
import Mathlib.Algebra.BigOperators.Field

/-! Information-density threshold under independent fixed-size raw blocks. -/
namespace BDC.Typical
open BDC.Channel BDC.Information BDC.Rate BDC.Subadditivity BDC.Packing Finset Filter Topology
open scoped BigOperators
noncomputable section

def like {m k : ℕ} (d : ℝ) (p : InputLaw m) (x : Fin k → Raw m) (y : Fin k → Out m) : ℝ :=
  ∏ i, (Krow d (1-d) (x i) (y i) / outputMass d (1-d) p.val (word m (y i)))

def threshold {m : ℕ} (d : ℝ) (p : InputLaw m) (η : ℝ) (k : ℕ) : ℝ :=
  Real.exp ((k:ℝ)*(mutualInfoBits d (1-d) p.val*Real.log 2 - η))

def miss {m : ℕ} (d : ℝ) (p : InputLaw m) (η : ℝ) (k : ℕ) : ℝ :=
  ∑ x : Fin k → Raw m, (∏ i,p.val (x i)) *
    ∑ y : Fin k → Out m, (∏ i,Krow d (1-d) (x i) (y i)) *
      flag (¬(threshold d p η k ≤ like d p x y))

private theorem tilt {X : Type*} [Fintype X] (q z : X → ℝ) (nn : ∀ x, 0 ≤ q x)
    (tot : ∑ x, q x = 1) (drift : ∑ x, q x*z x = -1) :
    ∃ t ρ : ℝ, 0<t ∧ 0≤ρ ∧ ρ<1 ∧ ∑ x, q x*Real.exp (t*z x) ≤ ρ := by
  let M := 1+∑ x, |z x|
  have M0 : 0 < M := by dsimp [M];positivity
  have bound (x) : |z x| ≤ M := by
    have v := single_le_sum (f:=fun a=>|z a|) (fun a (_ : a∈univ) => abs_nonneg _) (mem_univ x)
    dsimp [M];linarith
  let t := min (min (1/M) (1/(2*M^2))) (1/2)
  have t0 : 0<t := by dsimp [t]; positivity
  have sm : t*M≤1 := (le_div_iff₀ M0).mp ((min_le_left ..).trans (min_le_left ..))
  have small : t*(2*M^2) ≤ 1 := (le_div_iff₀ (by positivity)).mp ((min_le_left ..).trans (min_le_right ..))
  have half : t ≤ 1/2 := min_le_right ..
  let ρ := 1-t+(t*M)^2
  have r0 : 0≤ρ := by dsimp [ρ];nlinarith [sq_nonneg (t*M)]
  have r1 : ρ<1 := by dsimp [ρ];nlinarith [mul_le_mul_of_nonneg_left small t0.le]
  refine ⟨t,ρ,t0,r0,r1,?_⟩
  have cmp (x) : Real.exp (t*z x) ≤ 1+t*z x+(t*M)^2 := by
    have hab : |t*z x|≤t*M := by rw [abs_mul,abs_of_pos t0];exact mul_le_mul_of_nonneg_left (bound x) t0.le
    have r := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hab.trans sm))
    have s := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs] at s;linarith
  calc
    _ ≤ ∑ x, q x*(1+t*z x+(t*M)^2) := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (cmp x) (nn x))
    _ = _ := by
      simp only [mul_add,mul_one,sum_add_distrib,mul_left_comm (q _) t,←mul_sum,←sum_mul,tot,drift,one_mul,ρ]
      ring

private theorem factor {X Y : Type*} [Fintype X] [Fintype Y] (k : ℕ) (f : X → Y → ℝ) :
    (∑ x : Fin k → X, ∑ y : Fin k → Y, ∏ i, f (x i) (y i)) = (∑ a, ∑ b, f a b)^k := by
  classical
  calc
    _ = ∑ x : Fin k → X, ∏ i, ∑ b, f (x i) b :=
      sum_congr rfl fun x _ => (Fintype.prod_sum (fun i (b:Y) => f (x i) b)).symm
    _ = ∏ _i : Fin k, ∑ a, ∑ b, f a b := (Fintype.prod_sum (fun (_ : Fin k) (a:X) => ∑ b, f a b)).symm
    _ = _ := by simp

/-- Weak law for the true information-density statistic of independently
generated raw blocks and their actual individually deleted outputs. -/
theorem tiny {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (m : ℕ) (p : InputLaw m) {η : ℝ} (hη : 0<η) :
    Tendsto (fun k : ℕ => miss d p η k) atTop (𝓝 0) := by
  classical
  let R := Krow (n:=m) d (1-d)
  let Q := fun y : Out m => outputMass d (1-d) p.val (word m y)
  let I := mutualInfoBits d (1-d) p.val * Real.log 2
  let ell := fun (x : Raw m) (y : Out m) => Real.log (R x y)-Real.log (Q y)
  let J := fun v : Raw m × Out m => p.val v.1 * R v.1 v.2
  let z := fun v : Raw m × Out m => (I-η-ell v.1 v.2)/η
  have r0 (x y) : 0 ≤ R x y := row_nonneg _ _ hd (sub_nonneg.mpr hd1) _ _
  have j0 v : 0 ≤ J v := mul_nonneg (p.property.1 _) (r0 _ _)
  have tot : ∑ v, J v = 1 := by
    simp only [J,Fintype.sum_prod_type,R,←mul_sum,Krow_total (show d+(1-d)=1 by ring),mul_one,p.property.2]
  have mean : ∑ v, J v * ell v.1 v.2 = I := by
    simpa only [Fintype.sum_prod_type,J,ell,mul_assoc,info,divNat,term,mul_sum,R,Q,I,mix,Krow,outputMass]
      using info_row d (1-d) p.val
  have drift : ∑ v, J v * z v = -1 := by
    simp only [z,← mul_div_assoc,mul_sub,sum_sub_distrib,←sum_div,←sum_mul,tot,one_mul,mean]
    field_simp [hη.ne']; ring
  obtain ⟨t,ρ,tp,rp,ru,moment⟩ := tilt J z j0 tot drift
  have lb (k : ℕ) : 0 ≤ miss d p η k := sum_nonneg fun x _ => mul_nonneg
    (prod_nonneg fun _ _ => p.property.1 _) (sum_nonneg fun _ _ => mul_nonneg
      (prod_nonneg fun _ _ => r0 _ _) (flag_pos _))
  apply squeeze_zero lb _ (tendsto_pow_atTop_nhds_zero_of_lt_one rp ru)
  intro k
  let W := fun (x : Fin k → Raw m) (y : Fin k → Out m) => (∏ i,p.val (x i))*(∏ i,R (x i) (y i))
  have w0 (x y) : 0 ≤ W x y := mul_nonneg (prod_nonneg fun _ _ => p.property.1 _) (prod_nonneg fun _ _ => r0 _ _)
  have til (x y) (wp : W x y ≠ 0) (fail : ¬threshold d p η k ≤ like d p x y) : 0 ≤ ∑ i,z (x i,y i) := by
    obtain ⟨px,rx⟩ := mul_ne_zero_iff.mp wp
    have xp (i) := lt_of_le_of_ne (p.property.1 (x i)) ((Finset.prod_ne_zero_iff.mp px) i (mem_univ i)).symm
    have pp (i) := lt_of_le_of_ne (r0 (x i) (y i)) ((Finset.prod_ne_zero_iff.mp rx) i (mem_univ i)).symm
    have qp (i) : 0 < Q (y i) := (mul_pos (xp i) (pp i)).trans_le
      (single_le_sum (f:=fun a : Raw m => p.val a*R a (y i)) (fun a _ => j0 (a,y i)) (mem_univ (x i)))
    have lj : 0 < like d p x y := prod_pos fun i _ => div_pos (pp i) (qp i)
    have val : Real.log (like d p x y) = ∑ i, ell (x i) (y i) := by
      change Real.log (∏ i, R (x i) (y i) / Q (y i)) = _
      rw [Real.log_prod (fun i _ => (div_pos (pp i) (qp i)).ne')]
      exact sum_congr rfl fun i _ => Real.log_div (pp i).ne' (qp i).ne'
    have sm := Real.log_lt_log lj (lt_of_not_ge fail)
    rw [val,threshold,Real.log_exp] at sm
    simp only [z,←sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact div_nonneg (sub_nonneg.mpr (by simpa only [I,mul_sub] using sm.le)) hη.le
  calc
    _ ≤ ∑ x : Fin k → Raw m, ∑ y : Fin k → Out m, ∏ i, J (x i,y i)*Real.exp (t*z (x i,y i)) := by
      unfold miss
      simp_rw [mul_sum]
      apply sum_le_sum;intro x _
      apply sum_le_sum;intro y _
      rw [prod_mul_distrib,←Real.exp_sum,←mul_sum]
      change _ ≤ (∏ i,p.val (x i)*R (x i) (y i))*Real.exp _
      rw [prod_mul_distrib,←mul_assoc]
      change W x y * flag _ ≤ W x y * Real.exp _
      by_cases wp : W x y = 0
      · simp [wp]
      apply mul_le_mul_of_nonneg_left _ (w0 x y)
      by_cases bad : ¬threshold d p η k ≤ like d p x y
      · simpa [flag,bad] using Real.one_le_exp_iff.mpr (mul_nonneg tp.le (til x y wp bad))
      · simp [flag,bad,(Real.exp_pos _).le]
    _ = (∑ v, J v*Real.exp (t*z v))^k := by
      rw [Fintype.sum_prod_type]
      exact factor k (fun x y => J (x,y)*Real.exp (t*z (x,y)))
    _ ≤ ρ^k := pow_le_pow_left₀ (sum_nonneg fun v _ => mul_nonneg (j0 v) (Real.exp_pos _).le) moment _

end
end BDC.Typical
