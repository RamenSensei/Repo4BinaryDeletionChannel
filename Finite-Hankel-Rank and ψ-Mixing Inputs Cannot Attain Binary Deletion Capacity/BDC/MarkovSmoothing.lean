import BDC.Endpoints
import BDC.Tiling

/-! A vanishing fair-iid component makes every raw word strictly positive.
The original and all smoothed sources are stationary. -/
namespace BDC.MarkovSmoothing
open BDC.Cylinders BDC.Source BDC.Rate BDC.Information BDC.Claims Filter
open scoped Topology BigOperators
noncomputable section

def theta (i : ℕ) : ℝ := 1/(i+1:ℝ)

theorem theta_pos (i : ℕ) : 0<theta i := by unfold theta;positivity

theorem theta_le_one (i : ℕ) : theta i≤1 := by
  apply (div_le_iff₀ (by positivity : 0<(i+1:ℝ))).mpr
  simp

theorem theta_zero : Tendsto theta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def smooth (P : Family) (i : ℕ) : Family := fun w =>
  ⟨(1-theta i)*mass P w + theta i*mass fairLaw w,
    add_nonneg (mul_nonneg (sub_nonneg.mpr (theta_le_one _)) (P w).property.1)
      (mul_nonneg (theta_pos i).le (fairLaw w).property.1), by
    have a := mul_le_mul_of_nonneg_left (P w).property.2 (sub_nonneg.mpr (theta_le_one i))
    have b := mul_le_mul_of_nonneg_left (fairLaw w).property.2 (theta_pos i).le
    change (1-theta i)*(P w:ℝ)+theta i*(fairLaw w:ℝ)≤1
    linarith⟩

theorem smooth_mass (P : Family) (i : ℕ) (w : Word) :
    mass (smooth P i) w=(1-theta i)*mass P w+theta i*mass fairLaw w := rfl

theorem positive (P : Family) (i : ℕ) (w : Word) : 0<mass (smooth P i) w :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (theta_le_one i)) (P w).property.1)
    (mul_pos (theta_pos i) (by change 0<(1/2:ℝ)^w.length;positivity))

theorem stationary {P : Family} (st : Stationary P) (i : ℕ) : Stationary (smooth P i) := by
  refine ⟨by simp [smooth_mass,st.1,fair_stationary.1],fun w => ?_,fun w => ?_⟩
  · simp only [smooth_mass];rw [st.2.1 w,fair_stationary.2.1 w];ring
  · simp only [smooth_mass];rw [st.2.2 w,fair_stationary.2.2 w];ring

theorem converges (P : Family) : Tendsto (smooth P) atTop (𝓝 P) := by
  apply tendsto_pi_nhds.mpr
  intro w
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun i => (1-theta i)*mass P w+theta i*mass fairLaw w) atTop (𝓝 (mass P w))
  simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub theta_zero).mul_const (mass P w)).add (theta_zero.mul_const (mass fairLaw w))

/-- Smoothing lowers the information rate by at most a factor `1-theta`.
At deletion probability zero this gives the claimed raw entropy-rate bound. -/
theorem rate_lower {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {P : Family} (st : Stationary P) (i : ℕ) :
    (1-theta i)*rate d P ≤ rate d (smooth P i) := by
  let w (b : Bool) := if b then theta i else 1-theta i
  let S (b : Bool) := if b then fairLaw else P
  have nn (b : Bool) : 0≤w b := by cases b <;> simp only [w,Bool.false_eq_true,if_false,if_true] <;> first | exact (theta_pos i).le | exact sub_nonneg.mpr (theta_le_one i)
  have allw : ∑ b, w b=1 := by simp [w,Fintype.sum_bool]
  have blk (n : ℕ) : (1-theta i)*blockInfo d P n ≤ blockInfo d (smooth P i) n := by
    have c := BDC.Sliding.info_concave hd hd1 n w nn allw (fun b => marginal (S b) n) (fun b => marginal_nonneg _ n)
    have h : (fun x => ∑ b, w b*marginal (S b) n x)=marginal (smooth P i) n := by
      funext x;simp [Fintype.sum_bool,w,S,marginal,smooth_mass,add_comm]
    rw [h] at c
    simp only [Fintype.sum_bool,w,S,Bool.false_eq_true,if_false,if_true] at c
    have nf := mutualInfo_nonneg hd (sub_nonneg.mpr hd1) (marginal fairLaw n) (marginal_nonneg _ _) (marginal_total _ fair_stationary _)
    exact (le_add_of_nonneg_left (mul_nonneg (theta_pos i).le nf)).trans c
  apply le_of_tendsto_of_tendsto' ((blockInfo_tends_rate hd hd1 P st).const_mul _) (blockInfo_tends_rate hd hd1 _ (stationary st i))
  intro n
  simpa [mul_div_assoc] using div_le_div_of_nonneg_right (blk n) (Nat.cast_nonneg n)

end
end BDC.MarkovSmoothing
