import BDC.Subadditivity
import Mathlib.Logic.Equiv.Fin.Basic

/-! The two-bit experiment of TIT section VI.A, using the actual channel rows
and the ordinary unmarked mutual information defined in `BDC.Information`. -/
namespace BDC.Fair

open BDC.Channel BDC.Information

private theorem sum_two (f : Word → ℝ) :
    (∑ x : Raw 2, f (List.ofFn x)) =
      (f [true,true] + f [true,false]) + (f [false,true] + f [false,false]) := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp (fun x => f (List.ofFn x))]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, finTwoArrowEquiv_symm_apply]
  rfl

/-- Fair inputs give mass 1/4 to each of the four possible raw words. -/
noncomputable def fairTwo : Raw 2 → ℝ := fun _ => 1/4

theorem fairTwo_normalized : ∑ x, fairTwo x = 1 := by
  norm_num [fairTwo, Finset.sum_const, Fintype.card_pi]

/-- Independently averaged over every raw word and every pair of mask decisions. -/
theorem fairTwo_output (d r : ℝ) (y : Word) :
    outputMass d r fairTwo y = binMass d r 2 y.length * iidWord (1/2 : ℝ) (1/2) y := by
  rw [← iid_output_row (1/2 : ℝ) (1/2) d r (by norm_num)]
  unfold outputMass fairTwo
  rw [sum_two (fun x => (1 / 4 : ℝ) * row d r x y)]
  simp only [iidExpect]
  ring

/-- TIT section VI.A: per-input-bit finite-block mutual information for two
independent fair bits at any nondegenerate deletion probability. -/
theorem fairTwo_information {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (hdr : d + r = 1) :
    mutualInfoBits d r fairTwo / 2 = r - r * d / 2 := by
  rw [mutualInfoBits_eq_expectedLogRatio]
  unfold expectedLogRatio
  change (∑ x : Raw 2, (1/4 : ℝ) * expect d r (List.ofFn x) (fun y =>
      bits (row d r (List.ofFn x) y) - bits (outputMass d r fairTwo y))) / 2 = _
  rw [sum_two (fun x => (1/4 : ℝ) * expect d r x (fun y =>
      bits (row d r x y) - bits (outputMass d r fairTwo y)))]
  simp [fairTwo_output, row, expect, binMass, countExpect, iidWord]
  ring_nf
  have l2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have double (a : ℝ) (ha : a ≠ 0) : bits (a * 2) = bits a + 1 := by
    simp [bits, Real.log_mul ha (by norm_num : (2 : ℝ) ≠ 0), add_div, l2]
  have quarter (a : ℝ) (ha : a ≠ 0) : bits (a * (1/4)) = bits a - 2 := by
    have hlog : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      convert Real.log_pow (2 : ℝ) 2 using 1 <;> norm_num
    unfold bits
    rw [Real.log_mul ha (by norm_num : (1 / 4 : ℝ) ≠ 0),
      Real.log_div (by norm_num) (by norm_num), Real.log_one, hlog]
    field_simp
    ring
  rw [double _ (mul_ne_zero hd.ne' hr.ne'), quarter _ (pow_ne_zero _ hr.ne')]
  nlinarith [congrArg (fun t => t * r) hdr]

/-- Finite product-law expectation written over the same types of raw words as
`mutualInfoBits`. -/
theorem sum_iid_eq (p q : ℝ) (n : Nat) (f : Word → ℝ) :
    (∑ x : Raw n, iidWord p q (List.ofFn x) * f (List.ofFn x)) = iidExpect p q n f := by
  induction n generalizing f with
  | zero => simp [iidWord, iidExpect]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    rw [← e.sum_comp (fun x => iidWord p q (List.ofFn x) * f (List.ofFn x)),
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [e, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      iidWord, ↓reduceIte, Bool.false_eq_true, mul_assoc, ← Finset.mul_sum]
    rw [ih (fun u => f (true :: u)), ih (fun u => f (false :: u))]
    exact add_comm _ _

noncomputable def fairInput (n : ℕ) (x : Raw n) : ℝ :=
  iidWord (1/2 : ℝ) (1/2) (List.ofFn x)

private theorem fairWord (y : Word) :
    iidWord (1/2 : ℝ) (1/2) y = (1/2 : ℝ)^y.length := by
  induction y with
  | nil => simp [iidWord]
  | cons b y ih => simp only [iidWord, ite_self, ih, List.length_cons, pow_succ, mul_comm]

theorem fairInput_normalized (n : ℕ) : ∑ x, fairInput n x = 1 := by
  simp only [fairInput, fairWord, List.length_ofFn]
  simp [Fintype.card_pi]

theorem fair_output (d r : ℝ) (n : ℕ) (y : Word) :
    outputMass d r (fairInput n) y = binMass d r n y.length * (1/2 : ℝ)^y.length := by
  unfold outputMass fairInput
  rw [sum_iid_eq _ _ n (fun x => row d r x y), iid_output_row _ _ d r (by norm_num), fairWord]

private theorem count_const (d r : ℝ) (hdr : d+r=1) (n : Nat) (c : ℝ) :
    countExpect d r n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [countExpect, ih, ← add_mul, hdr, one_mul]

theorem mean_survivor_count (d r : ℝ) (hdr : d+r=1) (n : ℕ) :
    countExpect d r n (fun k => (k : ℝ)) = n*r := by
  induction n with
  | zero => simp [countExpect]
  | succ n ih =>
    have h := countExpect_linear d r 1 1 n (fun k => (k : ℝ)) (fun _ => (1 : ℝ))
    simp only [one_mul, count_const d r hdr] at h
    simp only [countExpect, Nat.cast_add, Nat.cast_one, h, ih]
    nlinarith [congrArg (fun t => t * (n : ℝ) * r) hdr]

/-- TIT section VI.A's constant-word score, for an arbitrary positive i.i.d.
reference bit, including the entropy of the observable output length.
Only internal cut positions are hidden when traces are concatenated. -/
theorem constant_rowScore {d r p q : ℝ} (hdr : d + r = 1) (_hp : 0 < p) (_hq : 0 < q)
    (_hpq : p + q = 1) (n : ℕ) (b : Bool) :
    rowScore d r (iidWord p q) (List.replicate n b) =
      -(n * r * bits (if b then q else p)) - lengthEntropy d r n := by
  let c := (if b then q else p)
  have hw (k : ℕ) : iidWord p q (List.replicate k b) = c^k := by
    induction k with
    | zero => simp [iidWord]
    | succ k ih =>
      rw [List.replicate_succ, iidWord, ih, pow_succ]
      exact mul_comm _ _
  have hb (k : ℕ) : bits (c^k) = k * bits c := by simp [bits, Real.log_pow]; ring
  unfold rowScore
  let f (k : ℕ) := bits (binMass d r n k) - (k : ℝ)*bits c
  have eq := expect_length d r (List.replicate n b) f
  simp only [List.length_replicate] at eq
  calc
    _ = expect d r (List.replicate n b) (fun y => f y.length) := by
      apply expect_congr_sublist
      intro y hy
      obtain ⟨k, _, rfl⟩ := List.sublist_replicate_iff.mp hy
      simp only [row_replicate, hw, hb, List.length_replicate, f]
    _ = countExpect d r n f := eq
    _ = _ := by
      have h := countExpect_linear d r 1 (-bits c) n (fun k => bits (binMass d r n k))
        (fun k => (k : ℝ))
      simp only [one_mul, neg_mul, ← sub_eq_add_neg, mean_survivor_count d r hdr] at h
      simpa only [f, lengthEntropy, c, sub_neg_eq_add, mul_comm, add_comm, sub_eq_add_neg,
        neg_mul, neg_neg] using h

/-- All-zero minus mean score under a fair i.i.d. source, at *every* block length.
Its conversion to a linear contrast uses an information subadditivity bound. -/
theorem fair_score_contrast {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (n : ℕ) :
    rowScore d (1-d) (iidWord (1/2) (1/2)) (List.replicate n false) -
        (∑ x, fairInput n x * rowScore d (1-d) (iidWord (1/2) (1/2)) (List.ofFn x)) =
      (n : ℝ)*(1-d) - mutualInfoBits d (1-d) (fairInput n) := by
  let Q := iidWord (1/2 : ℝ) (1/2)
  have hq (w : Word) : 0 < Q w := by simp only [Q, fairWord]; positivity
  have hcons (w : Word) : Q w = Q (w ++ [false]) + Q (w ++ [true]) := by
    simp only [Q, fairWord, List.length_append, List.length_cons, List.length_nil, pow_succ]; ring
  have form := information_radius hd hd1 (fairInput n)
    (fun x => (hq (List.ofFn x)).le) (fairInput_normalized n) Q hq rfl hcons
  have hdv : divergenceBits n (outputMass d (1-d) (fairInput n))
      (fun y => binMass d (1-d) n y.length * Q y) = 0 := by
    unfold divergenceBits
    simp only [fair_output, Q, fairWord, sub_self, mul_zero, sumWords_zero]
  rw [hdv, sub_zero] at form
  have hneg : bits (1/2 : ℝ) = -1 := by
    simp [bits, (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have score := constant_rowScore (d := d) (r := 1-d) (p := 1/2) (q := 1/2)
    (by ring) (by norm_num) (by norm_num) (by norm_num) n false
  simp only [Bool.false_eq_true, ↓reduceIte, hneg] at score
  change mutualInfoBits d (1-d) (fairInput n) =
      (∑ x, fairInput n x * rowScore d (1-d) (iidWord (1/2) (1/2)) (List.ofFn x)) +
        lengthEntropy d (1-d) n at form
  linarith

private theorem fairInput_append {n m : ℕ} (a : Raw n) (b : Raw m) :
    fairInput (n+m) (Fin.append a b) = fairInput n a * fairInput m b := by
  simp only [fairInput, fairWord, List.length_ofFn, pow_add]

private theorem fair_subadd {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (n m : ℕ) :
    mutualInfoBits d (1-d) (fairInput (n+m)) ≤ mutualInfoBits d (1-d) (fairInput n) +
      mutualInfoBits d (1-d) (fairInput m) := by
  have h := Subadditivity.block_append_le d (1-d) hd (sub_nonneg.mpr hd1) (by ring)
    (n := n) (m := m) (fairInput (n+m)) (fun x => by
      simp only [fairInput, fairWord]; positivity) (fairInput_normalized (n+m))
  simpa only [fairInput_append, ← Finset.mul_sum, ← Finset.sum_mul, fairInput_normalized,
    mul_one, one_mul] using h

/-- Linear score separation for the fair i.i.d. example, at each even length,
via the proved unmarked channel subadditivity and two-bit information. -/
theorem fair_contrast_even {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (k : ℕ) :
    (k : ℝ)*(1-d)*d ≤
      rowScore d (1-d) (iidWord (1/2) (1/2)) (List.replicate (k*2) false) -
        ∑ x, fairInput (k*2) x * rowScore d (1-d) (iidWord (1/2) (1/2)) (List.ofFn x) := by
  rw [fair_score_contrast hd hd1]
  have h2 : fairInput 2 = fairTwo := by
    funext x
    simp only [fairInput, fairWord, List.length_ofFn, fairTwo]
    norm_num
  have hs : mutualInfoBits d (1-d) (fairInput 2) / 2 = (1-d) - (1-d)*d/2 := by
    rw [h2]
    exact fairTwo_information hd (sub_pos.mpr hd1) (by ring)
  have iter : ∀ j : ℕ, mutualInfoBits d (1-d) (fairInput (j*2)) ≤
      j * mutualInfoBits d (1-d) (fairInput 2) := by
    intro j
    induction j with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, mutualInfoBits_eq_expectedLogRatio]
      simp [expectedLogRatio, outputMass, row, expect, fairInput, iidWord]
    | succ j ih =>
      rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
      exact (fair_subadd hd.le hd1.le (j*2) 2).trans (add_le_add ih (le_refl _))
  have ht := iter k
  have hf : mutualInfoBits d (1-d) (fairInput 2) = 2*((1-d)-(1-d)*d/2) := by linarith
  rw [hf] at ht
  push_cast
  linarith

/-- Two concrete supported same-length raw words can have arbitrarily large
score separation for the fair i.i.d. source. -/
theorem fair_unbounded_word_contrast {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (M : ℝ) :
    ∃ (n : ℕ) (u v : Raw n),
      0 < fairInput n u ∧ 0 < fairInput n v ∧
      M < rowScore d (1-d) (iidWord (1/2) (1/2)) (List.ofFn v) -
          rowScore d (1-d) (iidWord (1/2) (1/2)) (List.ofFn u) := by
  have hpos : 0 < (1-d)*d := mul_pos (sub_pos.mpr hd1) hd
  obtain ⟨k,hk⟩ := exists_nat_gt (M / ((1-d)*d))
  have hg := (div_lt_iff₀ hpos).mp hk
  let n := k*2
  let s := fun x : Raw n => rowScore d (1-d) (iidWord (1/2) (1/2)) (List.ofFn x)
  let a := ∑ x, fairInput n x * s x
  have positive (x : Raw n) : 0 < fairInput n x := by simp only [fairInput, fairWord]; positivity
  have ex : ∃ x : Raw n, s x ≤ a := by
    by_contra! h
    have hh := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
      (fun x _ => mul_lt_mul_of_pos_left (h x) (positive x))
    rw [← Finset.sum_mul, fairInput_normalized, one_mul] at hh
    exact (lt_irrefl a) hh
  obtain ⟨u,hu⟩ := ex
  let v : Raw n := fun _ => false
  refine ⟨n,u,v,positive u,positive v,?_⟩
  have hv : List.ofFn v = List.replicate n false := List.ofFn_const n false
  rw [hv]
  have hcontrast := fair_contrast_even hd hd1 k
  change _ ≤ rowScore d (1-d) (iidWord (1/2) (1/2)) (List.replicate n false) - a at hcontrast
  change M < _ - s u
  linarith

end BDC.Fair
