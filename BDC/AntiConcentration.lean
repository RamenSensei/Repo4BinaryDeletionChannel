import BDC.Fair
import Mathlib.Data.Nat.Choose.Central

/-! Anti-concentration of survivor counts. The finite proof first bounds the
largest fair-binomial atom and then represents a biased Bernoulli trial as a
thinned fair trial. -/
namespace BDC.AntiConcentration

open BDC.Channel
open scoped BigOperators
noncomputable section

theorem bin_formula (d r : ℝ) (n k : ℕ) :
    binMass d r n k = (n.choose k : ℝ) * r^k * d^(n-k) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [binMass, countExpect]
  | succ n ih =>
    cases k with
    | zero => simp [binMass_succ_zero, ih, pow_succ, mul_comm]
    | succ k =>
      rw [binMass_succ_succ, ih, ih, Nat.choose_succ_succ', Nat.cast_add, pow_succ r]
      by_cases h : k < n
      · have hh : n - k = (n-(k+1))+1 := by omega
        rw [show (n+1)-(k+1) = n-k by omega, hh, pow_succ d]
        ring
      · have hn : n < k+1 := by omega
        rw [Nat.choose_eq_zero_of_lt hn]
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add, Nat.add_sub_add_right]
        ring

private theorem count_nonneg (d r : ℝ) (hd : 0 ≤ d) (hr : 0 ≤ r) (n : ℕ)
    (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) : 0 ≤ countExpect d r n f := by
  induction n generalizing f with
  | zero => exact hf 0
  | succ n ih => exact add_nonneg (mul_nonneg hd (ih _ hf)) (mul_nonneg hr (ih _ fun k => hf (k+1)))

theorem count_mono (d r : ℝ) (hd : 0 ≤ d) (hr : 0 ≤ r) (n : ℕ)
    (f g : ℕ → ℝ) (h : ∀ k, f k ≤ g k) : countExpect d r n f ≤ countExpect d r n g := by
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ h) hd)
      (mul_le_mul_of_nonneg_left (ih _ _ fun k => h (k+1)) hr)

theorem atom_nonneg (d r : ℝ) (hd : 0 ≤ d) (hr : 0 ≤ r) (n k : ℕ) :
    0 ≤ binMass d r n k := by rw [bin_formula]; positivity

private theorem count_comp (a b c e : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    countExpect a b n (fun j => countExpect c e j f) =
      countExpect (a+b*c) (b*e) n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [countExpect]
    rw [countExpect_linear a b c e n _ _, ih f, ih (fun k => f (k+1))]
    ring

theorem count_jensen_sq (d r : ℝ) (hd : 0 ≤ d) (hr : 0 ≤ r) (h : d+r=1)
    (n : ℕ) (f : ℕ → ℝ) :
    (countExpect d r n f)^2 ≤ countExpect d r n (fun k => (f k)^2) := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    let a := countExpect d r n f
    let b := countExpect d r n (fun k => f (k+1))
    have hj : (d*a+r*b)^2 ≤ d*a^2+r*b^2 := by
      calc
        _ ≤ (d*a+r*b)^2 + d*r*(a-b)^2 := le_add_of_nonneg_right (by positivity)
        _ = (d+r)*(d*a^2+r*b^2) := by ring
        _ = _ := by rw [h, one_mul]
    exact hj.trans (add_le_add (mul_le_mul_of_nonneg_left (ih f) hd)
      (mul_le_mul_of_nonneg_left (ih (fun k => f (k+1))) hr))

theorem sum_bin_test (d r : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n+1), binMass d r n k * f k) = countExpect d r n f := by
  let x := List.replicate n false
  have hx : x.length = n := List.length_replicate
  have he (k : ℕ) : binMass d r n k * f k =
      expect d r x (fun y => if y.length = k then f k else 0) := by
    have hh := expect_length d r x (fun j => if j = k then 1 else 0)
    rw [hx] at hh
    unfold binMass
    rw [← hh, ← expect_mul_right]
    apply congrArg (expect d r x)
    funext y
    split <;> simp [*]
  have commute (s : Finset ℕ) (g : ℕ → Word → ℝ) :
      ∑ k ∈ s, expect d r x (g k) = expect d r x (fun y => ∑ k ∈ s, g k y) := by
    induction s using Finset.induction_on with
    | empty => simp [expect_zero]
    | insert k s hk ih => simp only [Finset.sum_insert hk, ih, expect_add]
  simp only [he]
  rw [commute, ← hx, ← expect_length d r x f]
  apply expect_congr_sublist
  intro y hy
  have hy' : y.length < x.length+1 := by have := hy.length_le; omega
  simp [hy']

theorem sum_atom (d r : ℝ) (h : d+r=1) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), binMass d r n k = 1 := by
  have h1 := sum_bin_test d r n (fun _ => 1)
  simp only [mul_one] at h1
  rw [h1]
  clear h1
  induction n with
  | zero => rfl
  | succ n ih => simp only [countExpect, ih, mul_one, h]

private def central (n : ℕ) : ℝ := n.centralBinom / (4:ℝ)^n

private theorem central_bound (m : ℕ) : (m+1 : ℝ)*central m ^2 ≤ 1 := by
  induction m with
  | zero => norm_num [central, Nat.centralBinom]
  | succ m ih =>
    have step := Nat.succ_mul_centralBinom_succ m
    have hstep : (m+1 : ℝ) * ((m+1).centralBinom : ℝ) =
        2*(2*m+1)*m.centralBinom := by exact_mod_cast step
    have rel : (2*(m+1 : ℝ)) * central (m+1) = (2*m+1)*central m := by
      unfold central
      rw [pow_succ]
      field_simp
      nlinarith
    have small : (m+2 : ℝ)*(2*m+1)^2 ≤ 4*(m+1)^3 := by nlinarith [show 0 ≤ (m : ℝ) by positivity]
    have s := mul_le_mul_of_nonneg_right small (sq_nonneg (central m))
    have ipp := mul_le_mul_of_nonneg_left ih (show 0 ≤ 4*(m+1 : ℝ)^2 by positivity)
    have hscaled : (2*(m+1 : ℝ))^2 * ((m+2 : ℝ)*central (m+1)^2) ≤ (2*(m+1 : ℝ))^2 := by
      calc
        _ = (m+2 : ℝ)*((2*(m+1 : ℝ))*central (m+1))^2 := by ring
        _ = (m+2 : ℝ)*((2*m+1)*central m)^2 := by rw [rel]
        _ ≤ _ := by linarith
    push_cast
    have hh := (mul_le_mul_iff_right₀ (show 0 < (2*(m+1 : ℝ))^2 by positivity)).mp
      (show (2*(m+1 : ℝ))^2 * ((m+2 : ℝ)*central (m+1)^2) ≤ (2*(m+1 : ℝ))^2 * 1 by simpa using hscaled)
    simpa only [add_assoc, one_add_one_eq_two] using hh

private theorem fair_even_le (m k : ℕ) :
    binMass (1/2 : ℝ) (1/2) (2*m) k ≤ central m := by
  rw [bin_formula]
  by_cases hk : k ≤ 2*m
  · have hsum : k+(2*m-k) = 2*m := by omega
    rw [mul_assoc, ← pow_add, hsum, pow_mul]
    have hh : ((2*m).choose k : ℝ) ≤ m.centralBinom := by exact_mod_cast Nat.choose_le_centralBinom k m
    norm_num
    unfold central
    simp only [one_mul,div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_right hh (show 0 ≤ (4:ℝ)⁻¹^m by positivity)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero,zero_mul]
    unfold central
    positivity

theorem fair_atom_sq (n k : ℕ) :
    (n+1 : ℝ)*(binMass (1/2 : ℝ) (1/2) n k)^2 ≤ 2 := by
  let m := n / 2
  have hn : n = 2*m ∨ n = 2*m+1 := by dsimp [m]; omega
  have hc : 0 ≤ central m := by unfold central; positivity
  have hnon := atom_nonneg (1/2 : ℝ) (1/2) (by norm_num) (by norm_num) n k
  have bound : binMass (1/2 : ℝ) (1/2) n k ≤ central m := by
    rcases hn with he|ho
    · rw [he]; exact fair_even_le m k
    · rw [ho]
      cases k with
      | zero => rw [binMass_succ_zero]; linarith [fair_even_le m 0]
      | succ k => rw [binMass_succ_succ]; linarith [fair_even_le m k, fair_even_le m (k+1)]
  have hs : (binMass (1/2 : ℝ) (1/2) n k)^2 ≤ (central m)^2 := by gcongr
  have hnm : (n+1:ℝ) ≤ 2*(m+1 : ℝ) := by
    rcases hn with he|he <;> rw [he] <;> push_cast <;> linarith
  calc
    _ ≤ 2*(m+1:ℝ)*(central m)^2 := mul_le_mul hnm hs (sq_nonneg _) (by positivity)
    _ ≤ 2 := by linarith [central_bound m]

theorem mean_reciprocal {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (hdr : d+r=1) (n : ℕ) :
    (r*(n+1:ℝ)) * countExpect d r n (fun k => ((k+1 : ℝ))⁻¹) ≤ 1 := by
  have step (k : ℕ) :
      r*(n+1 : ℝ) * (binMass d r n k * (k+1:ℝ)⁻¹) = binMass d r (n+1) (k+1) := by
    rw [bin_formula, bin_formula, Nat.add_sub_add_right, pow_succ r]
    have eq : (n+1 : ℝ)*(n.choose k : ℝ) = ((n+1).choose (k+1) : ℝ)*(k+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    have H := congrArg (fun t : ℝ => t * d^(n-k)) eq
    rw [← div_eq_mul_inv]
    field_simp
    linarith
  rw [← sum_bin_test, Finset.mul_sum]
  simp only [step]
  have total := sum_atom d r hdr (n+1)
  rw [Finset.sum_range_succ'] at total
  linarith [atom_nonneg d r hd hr.le (n+1) 0]

private theorem small_bias_atom_sq {r : ℝ} (hr : 0 < r) (hs : 2*r ≤ 1) (n k : ℕ) :
    r*(n+1 : ℝ)*binMass (1-r) r n k ^2 ≤ 1 := by
  let d := 1-2*r
  let s := 2*r
  let g := fun j => binMass (1/2 : ℝ) (1/2) j k
  have hd : 0 ≤ d := sub_nonneg.mpr hs
  have hsp : 0 < s := by dsimp [s]; positivity
  have hn : d+s=1 := by dsimp [d,s]; ring
  have th : binMass (1-r) r n k = countExpect d s n g := by
    unfold g binMass
    rw [count_comp]
    have h₁ : d+s*(1/2)=1-r := by dsimp [d,s]; ring
    have h₂ : s*(1/2)=r := by dsimp [s]; ring
    rw [h₁,h₂]
  rw [th]
  have hj := count_jensen_sq d s hd hsp.le hn n g
  have hpoint (j : ℕ) : g j^2 ≤ 2*((j+1:ℝ)⁻¹) := by
    rw [←div_eq_mul_inv, le_div_iff₀ (by positivity)]
    simpa only [g, mul_comm] using fair_atom_sq j k
  have he := count_mono d s hd hsp.le n _ _ hpoint
  have lin := countExpect_linear d s 2 0 n (fun j => (j+1:ℝ)⁻¹) (fun _ => 0)
  simp only [zero_mul,add_zero] at lin
  rw [lin] at he
  have hrec := mean_reciprocal hd hsp hn n
  have := mul_le_mul_of_nonneg_left (hj.trans he) (show 0 ≤ r*(n+1 : ℝ) by positivity)
  dsimp [s] at hrec
  linarith

/-- Uniform local bound for the actual binomial law. It is valid also at k=0
and outside the support. -/
theorem bin_atom_sq {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (n k : ℕ) :
    min r (1-r)*(n+1 : ℝ)*binMass (1-r) r n k ^2 ≤ 1 := by
  by_cases hk : k ≤ n
  · by_cases hs : 2*r ≤ 1
    · rw [min_eq_left (by linarith)]
      exact small_bias_atom_sq hr hs n k
    · have h := small_bias_atom_sq (r := 1-r) (by linarith) (by linarith) n (n-k)
      rw [min_eq_right (by linarith)]
      convert h using 2
      have hh := Nat.choose_symm hk
      rw [bin_formula, bin_formula, Nat.sub_sub_self hk, hh, show 1-(1-r)=r by ring]
      ring
  · rw [bin_formula, Nat.choose_eq_zero_of_lt (by omega)]
    norm_num

/-- Point mass at j of a sum of k+1 independent geometric failure counts.
The recurrence below derives the independent-trial convolution. -/
def negBin (q : ℝ) (k j : ℕ) := (1-q)*binMass q (1-q) (k+j) k

theorem negBin_one (q : ℝ) (j : ℕ) : negBin q 0 j = (1-q)*q^j := by
  simp [negBin, bin_formula]

private theorem negBin_succ_zero (q : ℝ) (k : ℕ) :
    negBin q (k+1) 0 = (1-q)*negBin q k 0 := by
  simp only [negBin, bin_formula, Nat.add_zero,Nat.choose_self,Nat.cast_one,one_mul,
    Nat.sub_self,pow_zero,mul_one,pow_succ]
  ring

private theorem negBin_pascal (q : ℝ) (k j : ℕ) :
    negBin q (k+1) (j+1) = q*negBin q (k+1) j + (1-q)*negBin q k (j+1) := by
  simp only [negBin]
  rw [show k+1+(j+1) = (k+1+j)+1 by omega, binMass_succ_succ,
    show k+(j+1) = k+1+j by omega]
  ring

theorem negBin_convolution (q : ℝ) (k j : ℕ) :
    negBin q (k+1) j = ∑ i ∈ Finset.range (j+1), (1-q)*q^i*negBin q k (j-i) := by
  induction j with
  | zero => simp [negBin_succ_zero]
  | succ j ih =>
    conv_rhs => rw [Finset.sum_range_succ']
    rw [negBin_pascal, ih, Finset.mul_sum]
    simp only [Nat.add_sub_add_right, Nat.sub_zero, pow_zero,mul_one, pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Uniform local bound for the sum of k+1 geometric waiting-time quotients.
The constant depends only on the geometric parameter. -/
theorem negBin_atom_le {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (k j : ℕ) :
    negBin q k j ≤ (1-q) / (Real.sqrt (min q (1-q)) * Real.sqrt (k+1 : ℝ)) := by
  have hm : 0 < min q (1-q) := lt_min hq (sub_pos.mpr hq1)
  have he := bin_atom_sq (r := 1-q) (sub_pos.mpr hq1) (by linarith) (k+j) k
  rw [show 1-(1-q) = q by ring, min_comm] at he
  have hb : 0 ≤ binMass q (1-q) (k+j) k := atom_nonneg q (1-q) hq.le (by linarith) _ _
  have small : min q (1-q)*(k+1 : ℝ)*binMass q (1-q) (k+j) k^2 ≤ 1 := by
    apply le_trans _ he
    gcongr; exact_mod_cast Nat.le_add_right k j
  have hroot := Real.sq_sqrt hm.le
  have hroot' := Real.sq_sqrt (show 0 ≤ (k+1:ℝ) by positivity)
  have hl : (binMass q (1-q) (k+j) k * (Real.sqrt (min q (1-q))*Real.sqrt (k+1 : ℝ)))^2 ≤ 1^2 := by
    simpa only [mul_pow,hroot,hroot',one_pow] using (show
      binMass q (1-q) (k+j) k^2 * (min q (1-q)*(k+1:ℝ)) ≤ 1 by linarith)
  have hl' : binMass q (1-q) (k+j) k * (Real.sqrt (min q (1-q))*Real.sqrt (k+1 : ℝ)) ≤ 1 :=
    (sq_le_sq₀ (by positivity) (by norm_num)).mp hl
  unfold negBin
  rw [le_div_iff₀ (by positivity)]
  simpa only [mul_assoc,mul_one] using mul_le_mul_of_nonneg_left hl' (show 0 ≤ 1-q by linarith)

/-- A geometric number of deleted symbols decomposes into an independent
residue s and a geometric quotient j. The residue law is strictly positive
and normalized when the period h is positive. -/
def residueWeight (d : ℝ) (h s : ℕ) := (1-d)*d^s/(1-d^h)

theorem residue_sum {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1) {h : ℕ} (hh : 0 < h) :
    ∑ s ∈ Finset.range h, residueWeight d h s = 1 := by
  have he : d^h < 1 := pow_lt_one₀ hd hd1 (by omega)
  simp only [residueWeight, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  have hw := geom_sum_mul d h
  field_simp [(sub_pos.mpr he).ne']
  linarith

theorem geometric_residue_factor {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1) {h : ℕ} (hh : 0 < h)
    (j s : ℕ) :
    (1-d)*d^(h*j+s) = residueWeight d h s * negBin (d^h) 0 j := by
  have he : d^h < 1 := pow_lt_one₀ hd hd1 (by omega)
  rw [residueWeight, negBin_one,pow_add,pow_mul]
  field_simp [(sub_pos.mpr he).ne']

end
end BDC.AntiConcentration
