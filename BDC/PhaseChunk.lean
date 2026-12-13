import BDC.CyclicGeometry
import BDC.ChunkTail
import BDC.Sliding

namespace BDC.PhaseChunk
open BDC.Cylinders BDC.Source BDC.Rate BDC.Information BDC.Chunk BDC.BlockVariance BDC.CyclicGeometry Finset
noncomputable section

/-- After an aligned raw history, discard one A-block and score the next.
Lower comparison can be used on f+L, which is pointwise nonnegative.
All phase averages have the required drift, even though their mixture need
not satisfy an ordinary one-gap lower product inequality. -/
theorem conditional_drift {P : Family} (S : System P) (hP : Stationary P)
    (A : ℕ) (hA : S.h ∣ A) (gap : S.G ≤ A) (f : Word → ℝ) (L θ : ℝ)
    (floor : ∀ w, w.length = A → -L ≤ f w)
    (avg : ∀ i, 2*θ+2*L+1 ≤ S.c*((∑ y : Raw A, marginal (S.phases i) A y*f (List.ofFn y)) + L))
    (u : Word) (hu : S.h ∣ u.length) :
    (∑ y : Raw A, joint P A u (List.ofFn y)*(2*θ+L-f (List.ofFn y))) ≤ -mass P u := by
  let G := fun y : Raw A => f (List.ofFn y)+L
  have gn (y : Raw A) : 0 ≤ G y := by dsimp [G];linarith [floor (List.ofFn y) (by simp)]
  have total (i) : ∑ y : Raw A, marginal (S.phases i) A y = 1 := by
    simpa [marginal,(S.consistent i).1] using BDC.Sliding.suffix_total _ (S.consistent i) A []
  have ph (i) : mass (S.phases i) u * (2*θ+2*L+1) ≤
      ∑ y : Raw A, joint (S.phases i) A u (List.ofFn y)*G y := by
    have comp : (∑ y : Raw A, S.c*mass (S.phases i) u * marginal (S.phases i) A y*G y) ≤ _ :=
      sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right
        (S.aligned i A gap hA u (List.ofFn y) hu (by simpa using hA)).1 (gn y))
    apply le_trans _ comp
    have ident : (∑ y : Raw A, S.c*mass (S.phases i) u * marginal (S.phases i) A y*G y) =
        mass (S.phases i) u * (S.c*((∑ y : Raw A, marginal (S.phases i) A y*f (List.ofFn y))+L)) := by
      simp only [G,mul_assoc,mul_add,sum_add_distrib,←mul_sum,mul_comm (marginal (S.phases i) A _) L,total,mul_one];ring
    rw [ident]
    exact mul_le_mul_of_nonneg_left (avg i) (S.phases i u).property.1
  have hj (y : Raw A) : joint P A u (List.ofFn y) = (∑ i,joint (S.phases i) A u (List.ofFn y)) / S.h := by
    simp only [joint,S.average,←sum_div];rw [sum_comm]
  have hpos : (0:ℝ) < S.h := by exact_mod_cast S.positive
  have dom : mass P u*(2*θ+2*L+1) ≤ ∑ y : Raw A,joint P A u (List.ofFn y)*G y := by
    rw [S.average u]
    simp only [hj,div_mul_eq_mul_div,←sum_div,sum_mul]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun (y : Raw A) (i : Fin S.h) => joint (S.phases i) A u (List.ofFn y)*G y)]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _=>ph i) hpos.le
  dsimp only [G] at dom
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,←sum_mul,joint_left P hP] at *
  linarith

/-- The subprobability second-order exponential estimate works pointwise in
the observed raw history, including histories of mass zero. -/
theorem conditional_moment {P : Family} (hP : Stationary P) (A h : ℕ) (Z : Raw A → ℝ)
    (drift : ∀ u : Word,h ∣ u.length →
      (∑ y, joint P A u (List.ofFn y)*Z y) ≤ -mass P u) :
    ∃ t q : ℝ, 0<t ∧ 0<q ∧ q<1 ∧ ∀ u : Word,h ∣ u.length →
      (∑ y, joint P A u (List.ofFn y)*Real.exp (t*Z y)) ≤ mass P u*q := by
  let M := 1+∑ y, |Z y|
  have M0 : 0 < M := by dsimp [M];positivity
  have bound (y) : |Z y| ≤ M := by
    have v := single_le_sum (f:=fun z=>|Z z|) (fun z (_ : z∈univ) => abs_nonneg _) (mem_univ y)
    dsimp [M];linarith
  let t := min (min (1/M) (1/(2*M^2))) (1/2)
  have t0 : 0<t := by dsimp [t]; positivity
  have sm : t*M≤1 := (le_div_iff₀ M0).mp ((min_le_left ..).trans (min_le_left ..))
  have small : t*(2*M^2) ≤ 1 := (le_div_iff₀ (by positivity)).mp ((min_le_left ..).trans (min_le_right ..))
  have half : t ≤ 1/2 := min_le_right ..
  let q := 1-t+(t*M)^2
  have q0 : 0<q := by dsimp [q];nlinarith [sq_nonneg (t*M)]
  have q1 : q<1 := by dsimp [q];nlinarith [mul_le_mul_of_nonneg_left small t0.le]
  refine ⟨t,q,t0,q0,q1,fun u hu=>?_⟩
  have cmp (y) : Real.exp (t*Z y) ≤ 1+t*Z y+(t*M)^2 := by
    have hab : |t*Z y|≤t*M := by rw [abs_mul,abs_of_pos t0];exact mul_le_mul_of_nonneg_left (bound y) t0.le
    have r := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hab.trans sm))
    have s := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs] at s;linarith
  calc
    _ ≤ ∑ y,joint P A u (List.ofFn y)*(1+t*Z y+(t*M)^2) := sum_le_sum (fun y _=>
      mul_le_mul_of_nonneg_left (cmp y) (sum_nonneg (fun _ _=>(P _).property.1)))
    _ ≤ _ := by
      simp only [mul_add,mul_one,sum_add_distrib,mul_left_comm (joint P A u _) t,←mul_sum,←sum_mul,joint_left P hP]
      dsimp [q];nlinarith [mul_le_mul_of_nonneg_left (drift u hu) t0.le]

end
end BDC.PhaseChunk
