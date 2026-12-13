import BDC.BlockLimit
import Mathlib.Algebra.BigOperators.Field

/-! A direct variance contraction from the one-gap lower product inequality.
The two-block statistic discards the raw gap. No rate of ordinary mixing is needed. -/
namespace BDC.BlockVariance
open BDC.Cylinders BDC.Source BDC.Rate BDC.Information
noncomputable section

/-- A coupling of two copies of μ puts at least c times the independent mass on
every pair. Disagreement across the pair removes at least c/2 of the variance. -/
theorem coupling_contraction {X : Type*} [Fintype X] (μ : X → ℝ) (J : X → X → ℝ)
    (f : X → ℝ) (c : ℝ) (h1 : ∑ x, μ x = 1) (mean0 : ∑ x, μ x * f x = 0)
    (left : ∀ x, ∑ y, J x y = μ x) (right : ∀ y, ∑ x, J x y = μ y)
    (cmp : ∀ x y, c*μ x*μ y ≤ J x y) :
    (∑ x, ∑ y, J x y * ((f x+f y)/2)^2) ≤ (1-c/2) * ∑ x, μ x*(f x)^2 := by
  let V := ∑ x, μ x*f x^2
  have jx : (∑ x, ∑ y, J x y * f x^2) = V := by simp only [← Finset.sum_mul, left,V]
  have jy : (∑ x, ∑ y, J x y * f y^2) = V := by rw [Finset.sum_comm]; simp only [← Finset.sum_mul, right,V]
  have diff : (∑ x, ∑ y, c*μ x*μ y*(f x-f y)^2) = 2*c*V := by
    have e (x y : X) : c*μ x*μ y*(f x-f y)^2 =
      c*((μ x*f x^2)*μ y) + c*(μ x*(μ y*f y^2)) - (2*c)*((μ x*f x)*(μ y*f y)) := by ring
    simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,h1,mean0,mul_one,one_mul,mul_zero,Finset.sum_const_zero,V]
    ring
  have bound : 2*c*V ≤ ∑ x, ∑ y, J x y * (f x-f y)^2 := by
    rw [← diff]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (cmp x y) (sq_nonneg _)
  have e (x y : X) : J x y *((f x+f y)/2)^2 =
    (J x y * f x^2 + J x y * f y^2)/2 - J x y*(f x-f y)^2/4 := by ring
  simp only [e,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib,jx,jy]
  change _ ≤ (1-c/2)*V
  linarith

theorem joint_left (P : Family) (hP : Stationary P) (g n : ℕ) (u : Word) :
    ∑ y : Raw n, joint P g u (List.ofFn y) = mass P u := by
  unfold joint
  rw [Finset.sum_comm]
  simp only [sum_suffix P hP]

theorem joint_right (P : Family) (hP : Stationary P) (g n : ℕ) (v : Word) :
    ∑ x : Raw n, joint P g (List.ofFn x) v = mass P v := by
  unfold joint
  rw [Finset.sum_comm]
  simp only [List.append_assoc,sum_prefix P hP]

/-- Pull a statistic on the two exterior blocks back to ordinary length
n+g+n words using the two explicit coordinate projections. -/
def separate {n g : ℕ} (f : Raw n → Raw n → ℝ) (x : Raw ((n+g)+n)) : ℝ :=
  f (fun i => x ((i.castAdd g).castAdd n)) (fun j => x (j.natAdd (n+g)))

theorem expectation_separate (P : Family) (n g : ℕ) (f : Raw n → Raw n → ℝ) :
    (∑ x, marginal P ((n+g)+n) x * separate (g:=g) f x) =
    ∑ u, ∑ v, joint P g (List.ofFn u) (List.ofFn v) * f u v := by
  rw [← (Fin.appendEquiv (n+g) n).sum_comp (fun x => marginal P _ x * separate f x),
    Fintype.sum_prod_type]
  change (∑ t : Raw (n+g), ∑ y : Raw n, marginal P _ (Fin.append t y) * separate f (Fin.append t y)) = _
  rw [← (Fin.appendEquiv n g).sum_comp
       (fun t => ∑ y : Raw n, marginal P _ (Fin.append t y) * separate f (Fin.append t y)), Fintype.sum_prod_type]
  simp only [Fin.appendEquiv,Equiv.coe_fn_mk,marginal,List.ofFn_fin_append,
    separate,Fin.append_left,Fin.append_right,joint,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]

theorem actual_contraction (P : Family) (hP : Stationary P) {g n : ℕ} {c C : ℝ}
    (bounds : ProductBounds P g c C) (f : Raw n → ℝ) (h0 : ∑ x, marginal P n x * f x = 0) :
    (∑ x, marginal P ((n+g)+n) x * (separate (g:=g) (fun u v => (f u+f v)/2) x)^2) ≤
    (1-c/2) * ∑ x, marginal P n x * f x^2 := by
  change (∑ x, marginal P ((n+g)+n) x * separate (g:=g) (fun u v => ((f u+f v)/2)^2) x) ≤ _
  rw [expectation_separate]
  exact coupling_contraction (marginal P n) (fun u v => joint P g (List.ofFn u) (List.ofFn v)) f c
    (marginal_total P hP n) h0 (fun u => joint_left P hP g n _) (fun v => joint_right P hP g n _)
    (fun u v => (bounds g le_rfl _ _).1)

def width (n g : ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => width n g k + g + width n g k

def pruned (n g : ℕ) (f : Raw n → ℝ) : (k : ℕ) → Raw (width n g k) → ℝ
  | 0 => f
  | k+1 => separate (g:=g) fun u v => (pruned n g f k u + pruned n g f k v)/2

theorem pruned_centered (P : Family) (hP : Stationary P) (n g : ℕ) (f : Raw n → ℝ)
    (h0 : ∑ x, marginal P n x * f x = 0) (k : ℕ) :
    ∑ x, marginal P (width n g k) x * pruned n g f k x = 0 := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    let N := width n g k
    let F := pruned n g f k
    change (∑ x, marginal P ((N+g)+N) x * separate (g:=g) (fun u v => (F u+F v)/2) x) = 0
    rw [expectation_separate]
    let J (u v : Raw N) := joint P g (List.ofFn u) (List.ofFn v)
    have jl (u : Raw N) : ∑ v, J u v = marginal P N u := joint_left P hP g N _
    have jr (v : Raw N) : ∑ u, J u v = marginal P N v := joint_right P hP g N _
    have l : (∑ u, ∑ v, J u v * F u) = 0 := by simpa only [← Finset.sum_mul, jl] using ih
    have r : (∑ u, ∑ v, J u v * F v) = 0 := by rw [Finset.sum_comm]; simpa only [← Finset.sum_mul,jr] using ih
    change (∑ u, ∑ v, J u v * ((F u+F v)/2)) = 0
    simp only [← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib,l,r,zero_add,zero_div]

theorem pruned_variance (P : Family) (hP : Stationary P) {n g : ℕ} {c C : ℝ} (hc1 : c ≤ 1)
    (bounds : ProductBounds P g c C) (f : Raw n → ℝ) (h0 : ∑ x, marginal P n x * f x = 0)
    (k : ℕ) :
    (∑ x, marginal P (width n g k) x * (pruned n g f k x)^2) ≤
      (1-c/2)^k * ∑ x, marginal P n x * (f x)^2 := by
  induction k with
  | zero => simp only [width,pruned,pow_zero,one_mul]; exact le_rfl
  | succ k ih =>
    have step := actual_contraction P hP bounds _ (pruned_centered P hP n g f h0 k)
    exact step.trans ((mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1-c/2)).trans_eq (by rw [pow_succ', mul_assoc]))

/-- Arbitrarily small centered second moment on explicitly defined binary
windows, obtained solely from one finite gap. -/
theorem small_chunk_variance (P : Family) (hP : Stationary P) {n g : ℕ} {c C : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (bounds : ProductBounds P g c C) (f : Raw n → ℝ)
    (h0 : ∑ x, marginal P n x * f x = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ k, (∑ x, marginal P (width n g k) x * (pruned n g f k x)^2) < ε := by
  let V := ∑ x, marginal P n x * (f x)^2
  have converge := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1-c/2)
    (by linarith : 1-c/2 < 1)).mul_const V
  have h := converge.eventually_lt_const (show 0*V < ε by simpa using hε)
  obtain ⟨k,hk⟩ := h.exists
  exact ⟨k, (pruned_variance P hP hc1 bounds f h0 k).trans_lt hk⟩

end
end BDC.BlockVariance
