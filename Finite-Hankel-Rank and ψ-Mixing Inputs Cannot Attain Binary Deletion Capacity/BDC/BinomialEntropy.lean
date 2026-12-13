import BDC.AntiConcentration
import Mathlib.Algebra.Order.Floor.Ring

/-! Discrete upper bound on the binomial Shannon entropy (nats), uniform over
the Bernoulli parameter. A two-sided geometric reference centered at floor(nr)
has width sqrt(n+1); the binomial second moment controls the cross-entropy. -/
namespace BDC.BinomialEntropy
open BDC.Channel BDC.AntiConcentration
open scoped BigOperators
noncomputable section

theorem centered_second_moment (d r : ℝ) (hdr : d+r=1) (n : ℕ) (c : ℝ) :
    countExpect d r n (fun k => ((k:ℝ)-c)^2) = n*r*d+((n:ℝ)*r-c)^2 := by
  induction n generalizing c with
  | zero => simp [countExpect]
  | succ n ih =>
    simp only [countExpect, Nat.cast_add, Nat.cast_one, ih c]
    have eq (k : ℕ) : ((k:ℝ)+1-c)^2 = ((k:ℝ)-(c-1))^2 := by ring
    simp only [eq,ih]
    rw [show d=1-r by linarith]
    ring

private def distance (k m : ℕ) := k-m+(m-k)

private theorem dist_cast (k m : ℕ) : (distance k m : ℝ) = |(k:ℝ)-m| := by
  unfold distance
  rcases le_total k m with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private theorem geom_bound {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) (N m : ℕ) :
    (1-v)*(∑ k ∈ Finset.range N, v^(distance k m)) ≤ 2-v^(m+1) := by
  induction N generalizing m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty,mul_zero]
    linarith [pow_le_one₀ hv hv1.le (n := m+1)]
  | succ N ih =>
    cases m with
    | zero =>
      simp only [distance, Nat.sub_zero, Nat.zero_sub, Nat.add_zero, Nat.zero_add, pow_one]
      have h := geom_sum_mul_neg v (N+1)
      nlinarith [pow_nonneg hv (N+1)]
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [distance, Nat.succ_sub_succ_eq_sub, Nat.zero_sub,Nat.sub_zero,Nat.zero_add]
      have h := ih m
      dsimp [distance] at h
      rw [pow_succ v (m+1)]
      linarith

private theorem gibbs_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    -p * Real.log p ≤ -p*Real.log q + q-p := by
  by_cases h : p=0
  · simp [h,hq.le]
  have hpos := lt_of_le_of_ne hp (Ne.symm h)
  have he := Real.log_le_sub_one_of_pos (div_pos hq hpos)
  rw [Real.log_div hq.ne' h] at he
  have hh := mul_le_mul_of_nonneg_right he hp
  simp only [sub_mul, div_mul_cancel₀ _ h, one_mul] at hh
  linarith

/-- Uniform upper bound in nats. Combined with `bin_atom_sq` this gives the
half-logarithmic asymptotic used in TIT (10), at fixed 0<r<1. -/
theorem entropy_upper {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (hdr : d+r=1) (n : ℕ) :
    -countExpect d r n (fun k => Real.log (binMass d r n k)) ≤
      (1/2)*Real.log (n+1:ℝ) + Real.log 4 + 1 := by
  let T := Real.sqrt (n+1:ℝ)
  let m := ⌊(n:ℝ)*r⌋₊
  let v := T/(T+1)
  let p := binMass d r n
  let q := fun k => v^(distance k m) / (2*(T+1))
  have hT : 1 ≤ T := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num)
  have ht : 0 < T := by linarith
  have ht2 : T^2 = (n+1:ℝ) := Real.sq_sqrt (by positivity)
  have hv : 0 < v := div_pos ht (by positivity)
  have hv1 : v < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hsub : 1-v = (T+1)⁻¹ := by unfold v; field_simp; ring
  have hp (k : ℕ) : 0 ≤ p k := atom_nonneg _ _ hd hr n k
  have hq (k : ℕ) : 0 < q k := by unfold q; positivity
  have hG := geom_bound hv.le hv1 (n+1) m
  rw [hsub] at hG
  have hqt : ∑ k ∈ Finset.range (n+1), q k ≤ 1 := by
    simp only [q,div_eq_mul_inv, ← Finset.sum_mul]
    rw [←div_eq_mul_inv, div_le_one (by positivity)]
    have hh := mul_le_mul_of_nonneg_left hG (show 0 ≤ T+1 by positivity)
    rw [←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul] at hh
    nlinarith [mul_nonneg (show 0 ≤ T+1 by positivity) (pow_nonneg hv.le (m+1))]
  have hlog : -Real.log v ≤ 1/T := by
    have le := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
    rw [Real.log_inv] at le
    unfold v at *
    calc
      _ ≤ _ := le
      _ = _ := by field_simp; ring
  have hμ : 0 ≤ (n:ℝ)*r := by positivity
  have hm : (m:ℝ) ≤ (n:ℝ)*r := Nat.floor_le hμ
  have hm' : (n:ℝ)*r < m+1 := Nat.lt_floor_add_one _
  have habs : (n*r-(m:ℝ))^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ n*r-m by linarith) (show 0 ≤ 1-(n*r-m) by linarith)]
  have vbound := centered_second_moment d r hdr n m
  have ord : r*d ≤ 1 := mul_le_one₀ (by linarith) hd (by linarith)
  have hh := count_jensen_sq d r hd hr hdr n (fun k => (distance k m:ℝ))
  have vsq (k : ℕ) : (distance k m:ℝ)^2 = ((k:ℝ)-m)^2 := by rw [dist_cast,sq_abs]
  simp only [vsq,vbound] at hh
  have hmean : countExpect d r n (fun k => (distance k m:ℝ)) ≤ T := by
    nlinarith [mul_le_mul_of_nonneg_left ord (show 0 ≤ (n:ℝ) by positivity)]
  have hlogq (k : ℕ) :
      -Real.log (q k) ≤ (distance k m:ℝ)/T + Real.log (2*(T+1)) := by
    rw [show q k = v^(distance k m)/(2*(T+1)) from rfl,Real.log_div (by positivity) (by positivity),Real.log_pow]
    have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (distance k m:ℝ) by positivity)
    simp only [div_eq_mul_inv] at hh ⊢
    linarith
  have sum := Finset.sum_le_sum (s := Finset.range (n+1))
    (fun k _ => gibbs_term (hp k) (hq k))
  have est := Finset.sum_le_sum (s := Finset.range (n+1)) (fun k _ => mul_le_mul_of_nonneg_left (hlogq k) (hp k))
  simp only [neg_mul,Finset.sum_neg_distrib,Finset.sum_sub_distrib, Finset.sum_add_distrib] at sum
  simp only [mul_add,mul_neg,div_eq_mul_inv,←mul_assoc,Finset.sum_add_distrib,
    Finset.sum_neg_distrib,← Finset.sum_mul] at est
  have ps : ∑ k ∈ Finset.range (n+1), p k = 1 := sum_atom _ _ hdr n
  have hdist := sum_bin_test d r n (fun k => (distance k m:ℝ))
  have hent := sum_bin_test d r n (fun k => Real.log (p k))
  change (∑ k ∈ Finset.range (n+1), p k * (distance k m:ℝ)) = _ at hdist
  change (∑ k ∈ Finset.range (n+1), p k * Real.log (p k)) = _ at hent
  rw [hdist,ps,one_mul] at est
  rw [hent,ps] at sum
  have hratio := mul_le_mul_of_nonneg_right hmean (inv_nonneg.mpr ht.le)
  rw [mul_inv_cancel₀ ht.ne'] at hratio
  have hscale := Real.log_le_log (by positivity : 0 < 2*(T+1)) (show 2*(T+1) ≤ 4*T by linarith)
  rw [Real.log_mul (by norm_num) ht.ne',show Real.log T = Real.log (n+1:ℝ)/2 from Real.log_sqrt (by positivity)] at hscale
  change -countExpect d r n (fun k => Real.log (p k)) ≤ _
  rw [← mul_add] at est
  linarith

end
end BDC.BinomialEntropy
