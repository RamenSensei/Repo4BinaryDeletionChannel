import BDC.RowSplit
import BDC.Window
import BDC.Capacity

/-! TIT VI.C, the output reference charge for a potentially edited input. -/
namespace BDC.ScoreGain

open BDC.Channel BDC.Information BDC.Subadditivity

private theorem commTerm {a b k : ℝ} (ha : 0 ≤ a) (_hk : 0 ≤ k) (hab : 0 < a → 0 < b) :
    term (a*k) (b*k) = k * term a b := by
  by_cases haz : a = 0
  · simp [haz,term]
  by_cases hkz : k = 0
  · simp [hkz,term]
  have hb := hab (lt_of_le_of_ne ha (Ne.symm haz))
  simp only [term, Real.log_mul haz hkz, Real.log_mul hb.ne' hkz]; ring

/-- Finite KL contraction through a stochastic matrix. Joint input support
is used only to handle zero-probability atoms. Neither marginal must have full support. -/
theorem stochastic_kl {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : X → ℝ) (T : X → Y → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (habs : ∀ x, 0 < p x → 0 < q x) (hk : ∀ x y, 0 ≤ T x y) (ht : ∀ x, ∑ y, T x y = 1) :
    divNat (BDC.EditCost.push p T) (BDC.EditCost.push q T) ≤ divNat p q := by
  have one (y : Y) : term (BDC.EditCost.push p T y) (BDC.EditCost.push q T y) ≤ ∑ x, T x y * term (p x) (q x) := by
    have := log_sum (fun x => p x*T x y) (fun x => q x*T x y)
      (fun x => mul_nonneg (hp x) (hk x y)) (fun x => mul_nonneg (hq x) (hk x y))
      (fun x h => mul_pos (habs x (pos_of_mul_pos_left h (hk x y))) (pos_of_mul_pos_right h (hp x)))
    simpa only [BDC.EditCost.push, divNat, commTerm (hp _) (hk _ _) (habs _)] using this
  calc
    _ ≤ ∑ y, ∑ x, T x y * term (p x) (q x) := Finset.sum_le_sum (fun y _ => one y)
    _ = _ := by rw [Finset.sum_comm]; simp only [← Finset.sum_mul,ht,one_mul,divNat]

private theorem exp_sub (d r : ℝ) (x : Word) (f g : Word → ℝ) :
    expect d r x (fun y => f y - g y) = expect d r x f - expect d r x g := by
  induction x generalizing f g with
  | nil => rfl
  | cons b x ih => simp only [expect,ih]; ring

/-- The expected score minus mutual information is a length-free reference
charge. It is an expectation of a log-ratio, with no assertion of nonnegativity. -/
theorem score_minus_info {n : Nat} (d r : ℝ) (p : Raw n → ℝ) (Q : Word → ℝ) :
    ((∑ x, p x * rowScore d r Q (List.ofFn x)) - mutualInfoBits d r p) * Real.log 2 =
      ∑ y : Out n, term (outputMass d r p (word n y)) (Q (word n y)) := by
  let m := outputMass d r p
  have nl := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have one (x : Raw n) :
      (rowScore d r Q (List.ofFn x) -
        expect d r (List.ofFn x) (fun y => bits (row d r (List.ofFn x) y) - bits (m y))) * Real.log 2 =
      expect d r (List.ofFn x) (fun y => Real.log (m y)-Real.log (Q y)) := by
    unfold rowScore
    simp only [exp_sub]
    rw [show ∀ (a b c : ℝ), (a-b-(a-c))= c-b by intros; ring, sub_mul, ← expect_mul_right, ← expect_mul_right]
    simp [bits,div_mul_cancel₀ _ nl]
  rw [mutualInfoBits_eq_expectedLogRatio]
  unfold expectedLogRatio
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  have rhs := sum_out n (fun y => term (m y) (Q y))
  rw [rhs]
  unfold term
  rw [sum_outputMass_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_sub, mul_assoc]
  exact congrArg (p x * ·) (one x)

/-- If the unperturbed output is dominated by h times Q, the entire score
charge of an edited source is at most its raw KL plus log h. This is the
finite form of the length-entropy cancellation in TIT VI.C. The Q cylinder
need only be positive on each word, and is never used as a variable-length
probability law in KL. -/
theorem edited_info_lower {n : Nat} {d r h : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (hdr : d+r=1)
    (p q : Raw n → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (habs : ∀ x, 0 < p x → 0 < q x) (ht : ∑ x, p x = 1)
    (Q : Word → ℝ) (hQ : ∀ y, 0 < Q y) (hh : 0 < h)
    (hdom : ∀ y, outputMass d r q y ≤ h*Q y) :
    (∑ x, p x * rowScore d r Q (List.ofFn x)) -
      (BDC.EditCost.kl p q + Real.log h) / Real.log 2 ≤ mutualInfoBits d r p := by
  let T (x : Raw n) (y : Out n) := Krow d r x y
  let m := BDC.EditCost.push p T
  let m₀ := BDC.EditCost.push q T
  have hk (x : Raw n) (y : Out n) : 0 ≤ T x y := row_nonneg d r hd hr _ _
  have hst (x : Raw n) : ∑ y, T x y = 1 := Krow_total hdr x
  have mp (y : Out n) : 0 ≤ m y := Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hk x y)
  have m1 : ∑ y, m y = 1 := by
    dsimp [m,BDC.EditCost.push]
    rw [Finset.sum_comm]; simp only [← Finset.mul_sum,hst,mul_one,ht]
  have hterms (y : Out n) :
      term (m y) (Q (word n y)) ≤ term (m y) (m₀ y) + m y * Real.log h := by
    by_cases hz : m y = 0
    · simp [hz,term]
    have hpos : 0 < m y := lt_of_le_of_ne (mp _) (Ne.symm hz)
    obtain ⟨x,_,hx⟩ := (Finset.sum_pos_iff_of_nonneg (fun x (_ : x ∈ Finset.univ) => mul_nonneg (hp x) (hk x y))).mp hpos
    have hqpos : 0 < m₀ y := (mul_pos (habs x (pos_of_mul_pos_left hx (hk x y)))
      (pos_of_mul_pos_right hx (hp x))).trans_le
      (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hq j) (hk j y)) (Finset.mem_univ x))
    have hlog := Real.log_le_log hqpos (hdom (word n y))
    rw [Real.log_mul hh.ne' (hQ _).ne'] at hlog
    unfold term
    nlinarith [mul_le_mul_of_nonneg_left hlog (mp y)]
  have sumh := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hterms y)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, m1, one_mul] at sumh
  have dpi := stochastic_kl p q T hp hq habs hk hst
  have upper : (∑ y : Out n, term (outputMass d r p (word n y)) (Q (word n y))) ≤
      BDC.EditCost.kl p q + Real.log h := sumh.trans (add_le_add dpi (le_refl _))
  rw [← score_minus_info] at upper
  have lower := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr upper
  linarith


open BDC.Cylinders (Stationary Family mass)
open BDC.Thinning BDC.Source

theorem retained_positive {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (P : Family) (hP : Stationary P)
    (g : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (bounds : ProductBounds P g c C)
    (letters : ∀ b : Bool, 0 < mass P [b]) (y : Word) : 0 < retained d P y := by
  obtain ⟨l,_,hl,_,h⟩ := retained_product hd hd1 P hP g hc hC bounds letters
  have δ : ENNReal.ofReal d < 1 := by simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd.le).mpr hd1
  have single (b : Bool) : retained d P [b] = mass P [b] := by
    unfold retained
    rw [one_letter _ δ _ (raw_left P hP) b]
    exact ENNReal.toReal_ofReal (letters b).le
  induction y with
  | nil => change 0 < (ENNReal.ofReal (mass P [])).toReal
           rw [hP.1]; norm_num
  | cons b y ih =>
    have i := (h [b] y).1
    rw [single] at i
    exact (mul_pos (mul_pos hl (letters b)) ih).trans_le i

/-- Under TIT Theorem 1's unphased product comparison, every supported edited
n-block law pays at most its raw KL to the original marginal in the score
lower bound. The Q used here is the actual stationary retained law of P. -/
theorem stationary_edited_info_lower {n : Nat} {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (P : Family) (hP : Stationary P) (g : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (bounds : ProductBounds P g c C) (letters : ∀ b : Bool, 0 < mass P [b])
    (p : Raw n → ℝ) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1)
    (habs : ∀ x, 0 < p x → 0 < marginal P n x) :
    (∑ x, p x * rowScore d (1-d) (retained d P) (List.ofFn x)) -
      BDC.EditCost.kl p (marginal P n) / Real.log 2 ≤ mutualInfoBits d (1-d) p := by
  simpa only [Real.log_one,add_zero] using edited_info_lower (h := 1) hd.le
    (sub_nonneg.mpr hd1.le) (by ring) p (marginal P n) hp (marginal_nonneg P n) habs ht _
    (retained_positive hd hd1 P hP g hc hC bounds letters) zero_lt_one
    (fun y => by simpa using outputMass_le_retained hd.le hd1.le P hP n y hd1)

end BDC.ScoreGain
