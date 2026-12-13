import BDC.CyclicMean
import BDC.CyclicProbe

/-! All phases admit the same aligned probe length. The lower bound for each
individual predictor is valid even for a deterministic raw input. -/
namespace BDC.CyclicProbeMean
open BDC.Channel BDC.Information BDC.Thinning BDC.Source BDC.Rate BDC.Probe
open BDC.Cylinders (Stationary Family mass)
open BDC.CyclicGeometry BDC.MeanScore Filter
open scoped Topology
noncomputable section

theorem predictor_floor {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (Q : Word → ℝ)
    (hq : ∀ y, 0 < Q y) (h0 : Q [] = 1)
    (cons : ∀ w, Q (w++[false])+Q (w++[true])=Q w) (u : Word) :
    -Real.log (u.length+1:ℝ) ≤ predictor d (1-d) Q u := by
  classical
  let p := fun x : Raw u.length => if x=u.get then (1:ℝ) else 0
  have pos (x) : 0 ≤ p x := by dsimp [p];split <;> norm_num
  have tot : ∑ x, p x = 1 := by simp [p]
  have bd := predictor_mean_lower hd (sub_nonneg.mpr hd1) (by ring) u.length p pos tot Q hq h0 cons
  have mi := mutualInfo_nonneg hd (sub_nonneg.mpr hd1) p pos tot
  have rhs : (∑ x, p x * predictor d (1-d) Q (List.ofFn x)) = predictor d (1-d) Q u := by simp [p,ite_mul]
  rw [rhs] at bd
  linarith [mul_nonneg mi (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

theorem choose_length {d : ℝ} {P : Family} (S : System P) (hd : 0 < d) (hd1 : d < 1)
    (hp : Stationary P) (letters : ∀ b : Bool, 0 < mass P [b]) (hr : 0 < rate d P) (K : ℝ) :
    ∃ A : ℕ, 0 < A ∧ S.h ∣ A ∧ S.G ≤ A ∧ ∀ i : Fin S.h,
      2*(Real.log K+2)+2*Real.log (A+1:ℝ)+1 ≤
        S.c*((∑ x : Raw A, marginal (S.phases i) A x * predictor d (1-d) (retained d P) (List.ofFn x))+
          Real.log (A+1:ℝ)) := by
  let Q := retained d P
  let t := 2*(Real.log K+2)+1
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have cq : 0 < S.c * (rate d P * Real.log 2) := mul_pos S.lower_pos (mul_pos hr hL)
  have ts (i : Fin S.h) := (CyclicMean.phase_mean_limit hd hd1 S hp letters (S.retained_positive hd hd1 hp letters) i).mul_const (Real.log 2)
  have sub (i : Fin S.h) := ((ts i).add log_length_per_site).const_mul S.c
  have tiny := (log_length_per_site.const_mul 2).add (tendsto_const_div_atTop_nhds_zero_nat t)
  have event (i : Fin S.h) : ∀ᶠ n : ℕ in atTop, 2*Real.log (n+1:ℝ)+t ≤
      S.c*(mean d (S.phases i) Q n * Real.log 2 + Real.log (n+1:ℝ)) := by
    have low := (sub i).sub tiny
    simp only [add_zero,mul_zero,sub_zero] at low
    have b := low.eventually_const_lt cq
    filter_upwards [b,eventually_gt_atTop (0:ℕ)] with n hn np
    change 0 < S.c*(mean d (S.phases i) Q n / n * Real.log 2 + Real.log (n+1:ℝ)/n) -
      (2*(Real.log (n+1:ℝ)/n)+t/n) at hn
    have nr := Nat.cast_pos (α:=ℝ).mpr np
    have clean := mul_pos hn nr
    field_simp [nr.ne'] at clean
    linarith
  have all := Filter.eventually_all.mpr event
  obtain ⟨N,hN⟩ := eventually_atTop.mp all
  let A := S.h * (max N S.G + 1)
  have cap : max N S.G+1 ≤ A := Nat.le_mul_of_pos_left _ S.positive
  refine ⟨A,by omega,dvd_mul_right ..,by omega,fun i => ?_⟩
  have bound := hN A (by omega) i
  rw [← mean_nat]
  dsimp only [t,Q] at bound
  linarith

end
end BDC.CyclicProbeMean
