import BDC.Channel
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fragment of TIT Lemma 4, Section V. The deterministic stage sees the trace and
a Boolean likelihood test. Neither the estimator nor its search predicate takes
the true cut, the true probe endpoints, or information about previous successes.

All search comparisons are exact. `lo` and `hi` encode floor(8 r g) and ceil(8 r g).
This representation permits integer arithmetic on the literal real-valued search interval
in the paper without assuming r is rational. -/

namespace BDC.Cuts

def Close (x y radius : Nat) : Prop :=
  x ≤ y + radius ∧ y ≤ x + radius

/-- All valid words are half-open intervals [endIndex-length,endIndex). -/
def fragment (trace : List Bool) (endIndex length : Nat) : List Bool :=
  (trace.drop (endIndex - length)).take length

/-- Integer parameters obtained from the expected survivor count in the probe gap.
`rounded` is a nearest integer, which may use either tie convention. -/
structure Gap where
  lo : Nat
  hi : Nat
  rounded : Nat
  le_ceil : lo ≤ hi
  ceil_le : hi ≤ lo + 1
  round_upper : 8 * rounded ≤ lo + 4
  round_lower : hi ≤ 8 * rounded + 4

def candidate (trace : List Bool) (test : List Bool → Bool)
    (center radius maxLen : Nat) (g : Gap) (p : Nat × Nat) : Bool :=
  decide (0 < p.2 ∧ p.2 ≤ maxLen ∧ p.2 ≤ p.1 ∧ p.1 ≤ trace.length ∧
          8 * center ≤ 8 * p.1 + g.lo + 16 * radius ∧
          8 * p.1 + g.hi ≤ 8 * center + 16 * radius) &&
    test (fragment trace p.1 p.2)

private def pairs (traceLen maxLen : Nat) : List (Nat × Nat) :=
  (List.range (traceLen + 1)).flatMap fun e =>
    (List.range maxLen).map fun i => (e, i + 1)

private theorem pair_mem {e k n m : Nat} (he : e ≤ n) (hk : 0 < k) (hm : k ≤ m) :
    (e, k) ∈ pairs n m := by
  apply List.mem_flatMap.mpr
  refine ⟨e, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
  exact ⟨k - 1, List.mem_range.mpr (by omega), by simp [show k - 1 + 1 = k by omega]⟩

private def search (trace : List Bool) (test : List Bool → Bool)
    (center radius maxLen : Nat) (g : Gap) : Option (Nat × Nat) :=
  (pairs trace.length maxLen).find? (candidate trace test center radius maxLen g)

/-- An executable single stage. `rawCut` is the known raw index t, used only
for clipping. `center` is the previous estimate. -/
def stage (trace : List Bool) (test : List Bool → Bool)
    (center radius maxLen rawCut : Nat) (g : Gap) : Nat :=
  match search trace test center radius maxLen g with
  | none => center
  | some (e, _) => min rawCut (e + g.rounded)

/-- A positive test on a *prelisted* pair (offset, length) from one of the true
probe endpoints, requiring the entire fragment to exist in the finite exterior.
`a` and `b` are the true endpoints of the probe trace; `nt` is the true cut. -/
def exteriorHit (trace : List Bool) (test : List Bool → Bool)
    (a b nt radius maxLen : Nat) : Prop :=
  ∃ o k : Nat, o ≤ 4 * radius ∧ 0 < k ∧ k ≤ maxLen ∧
    ((o + k ≤ a ∧ test (fragment trace (a - o) k) = true) ∨
     (b + o + k ≤ nt ∧ test (fragment trace (b + o + k) k) = true))

private theorem candidate_spec {trace : List Bool} {test : List Bool → Bool}
    {center radius maxLen e k : Nat} {g : Gap}
    (h : candidate trace test center radius maxLen g (e,k) = true) :
    (0 < k ∧ k ≤ maxLen ∧ k ≤ e ∧ e ≤ trace.length ∧
     8 * center ≤ 8 * e + g.lo + 16 * radius ∧
     8 * e + g.hi ≤ 8 * center + 16 * radius) ∧ test (fragment trace e k) = true := by
  simpa [candidate] using h

/-- TIT V.3. On good primitive events the implementation makes a half-radius
update, uniformly over traces and tests. The assumptions state exactly which
random witnesses would have to be bounded to obtain the probabilistic lemma. -/
theorem stage_halves {trace : List Bool} {test : List Bool → Bool}
    {center radius maxLen rawCut a b nt : Nat} {g : Gap}
    (hprobe : 8 * maxLen ≤ radius)
    (hgapFar : 80 * radius ≤ g.lo)
    (hcenter : Close center nt radius)
    (hgoodGapLo : 8 * (nt - b) ≤ g.lo + radius)
    (hgoodGapHi : g.hi ≤ 8 * (nt - b) + radius)
    (hab : a < b) (hb : b ≤ nt) (hnt : nt ≤ trace.length)
    (hraw : nt ≤ rawCut) (hlength : b - a ≤ maxLen)
    (htrue : test (fragment trace b (b - a)) = true)
    (hfalse : ¬exteriorHit trace test a b nt radius maxLen) :
    Close (stage trace test center radius maxLen rawCut g) nt (radius / 2) := by
  obtain ⟨hc₁, hc₂⟩ := hcenter
  have lg := g.le_ceil
  have ug := g.ceil_le
  have rg₁ := g.round_upper
  have rg₂ := g.round_lower
  have hgenuine : candidate trace test center radius maxLen g (b, b-a) = true := by
    simp only [candidate, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, hlength, by omega, by omega, by omega, by omega⟩, htrue⟩
  unfold stage
  cases hs : search trace test center radius maxLen g with
  | none =>
    have hno := List.find?_eq_none.mp (show (pairs trace.length maxLen).find? _ = none from hs)
    exact False.elim (hno _ (pair_mem (by omega : b ≤ trace.length) (by omega) hlength) hgenuine)
  | some p =>
    obtain ⟨e,k⟩ := p
    have hh := List.find?_some (show (pairs trace.length maxLen).find? _ = some (e,k) from hs)
    obtain ⟨⟨hk, hkl, hke, _, hleft, hright⟩, hpass⟩ := candidate_spec hh
    have e_before : e ≤ nt := by omega
    have hfirst : a < e := by
      apply Classical.byContradiction
      intro h
      apply hfalse
      refine ⟨a-e, k, by omega, hk, hkl, Or.inl ⟨by omega, ?_⟩⟩
      simpa [show a - (a-e) = e by omega] using hpass
    have hlast : e < b + k := by
      apply Classical.byContradiction
      intro h
      apply hfalse
      refine ⟨e-k-b, k, by omega, hk, hkl, Or.inr ⟨by omega, ?_⟩⟩
      simpa [show b + (e-k-b) + k = e by omega] using hpass
    simp only [Close]
    omega

/-- The worst-case move is bounded even when the incoming estimate, the gap or
the probe test is bad. This is the deterministic input to first-failure summation. -/
theorem stage_motion {trace : List Bool} {test : List Bool → Bool}
    {center radius maxLen rawCut : Nat} {g : Gap} (h : center ≤ rawCut) :
    Close (stage trace test center radius maxLen rawCut g) center (2*radius+1) := by
  unfold stage
  cases hs : search trace test center radius maxLen g with
  | none => simp only [Close]; constructor <;> omega
  | some p =>
    obtain ⟨e,k⟩ := p
    have hh := List.find?_some (show (pairs trace.length maxLen).find? _ = some (e,k) from hs)
    obtain ⟨⟨_, _, _, _, hlow, hhigh⟩, _⟩ := candidate_spec hh
    have := g.round_upper
    have := g.round_lower
    have := g.le_ceil
    simp only [Close]
    omega

end BDC.Cuts

namespace BDC.Information

open Channel

/-- All input words in a fixed raw window, including the unique length-zero word. -/
abbrev Raw (n : Nat) := Fin n → Bool

noncomputable def bits (x : ℝ) : ℝ := Real.log x / Real.log 2

private theorem bits_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    bits (x*y) = bits x + bits y := by
  simp [bits, Real.log_mul hx hy, add_div]

/-- True unmarked output law, obtained by mixing actual deletion rows. -/
noncomputable def outputMass (d r : ℝ) {n : Nat} (p : Raw n → ℝ) (y : Word) : ℝ :=
  ∑ x, p x * row d r (List.ofFn x) y

/-- I(X;Y) in bits, using the expected log likelihood ratio. Zero-probability
terms have zero weight, including when both the row and its mixture vanish. -/
noncomputable def expectedLogRatio (d r : ℝ) {n : Nat} (p : Raw n → ℝ) : ℝ :=
  ∑ x, p x * expect d r (List.ofFn x)
    (fun y => bits (row d r (List.ofFn x) y) - bits (outputMass d r p y))

/-- Entropy of the unmarked mixture minus the mean row entropy, in bits. -/
noncomputable def mutualInfoBits (d r : ℝ) {n : Nat} (p : Raw n → ℝ) : ℝ :=
  sumWords n (fun y => (Real.negMulLog (outputMass d r p y) -
    ∑ x, p x * Real.negMulLog (row d r (List.ofFn x) y)) / Real.log 2)

/-- The length-free score in TIT Section VI. Q is a cylinder law on a fixed
length at a time; it need not sum to one on the disjoint union of lengths. -/
noncomputable def rowScore (d r : ℝ) (Q : Word → ℝ) (x : Word) : ℝ :=
  expect d r x (fun y => bits (row d r x y) - bits (Q y))

/-- Discrete KL in bits over the disjoint union of output lengths 0 to n.
This expression is used for strictly positive reference mass on that support. -/
noncomputable def divergenceBits (n : Nat) (m q : Word → ℝ) : ℝ :=
  sumWords n (fun y => m y * (bits (m y) - bits (q y)))

/-- Entropy in bits of the actual Bernoulli survivor count. -/
noncomputable def lengthEntropy (d r : ℝ) (n : Nat) : ℝ :=
  -countExpect d r n (fun k => bits (binMass d r n k))

private theorem sumWords_sum {ι : Type} [Fintype ι] (n : Nat) (f : ι → Word → ℝ) :
    sumWords n (fun y => ∑ i, f i y) = ∑ i, sumWords n (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sumWords, ih, Finset.sum_add_distrib]

private theorem sumWords_smul (n : Nat) (c : ℝ) (f : Word → ℝ) :
    sumWords n (fun y => c * f y) = c * sumWords n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sumWords, ih, mul_add]

/-- Integration against the unmarked output law is expectation of the same
statistic over the input and that input's deletion experiment. -/
theorem sum_outputMass_mul {n : Nat} (d r : ℝ) (p : Raw n → ℝ) (f : Word → ℝ) :
    sumWords n (fun y => outputMass d r p y * f y) =
      ∑ x, p x * expect d r (List.ofFn x) f := by
  simp only [outputMass, Finset.sum_mul, mul_assoc]
  rw [sumWords_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [sumWords_smul]
  congr 1
  simpa only [List.length_ofFn] using sum_row_mul d r (List.ofFn x) f

/-- The entropy-difference and expected-log-ratio definitions agree even when
some input or output words have zero probability. -/
theorem mutualInfoBits_eq_expectedLogRatio (d r : ℝ) {n : Nat} (p : Raw n → ℝ) :
    mutualInfoBits d r p = expectedLogRatio d r p := by
  let w (x : Raw n) (y : Word) := row d r (List.ofFn x) y
  let m := outputMass d r p
  have term (y : Word) :
      (Real.negMulLog (m y) - ∑ x, p x * Real.negMulLog (w x y)) / Real.log 2 =
      ∑ x, p x * (w x y * (bits (w x y) - bits (m y))) := by
    have conv (a : ℝ) : Real.negMulLog a / Real.log 2 = -(a * bits a) := by
      simp only [Real.negMulLog, bits]; ring
    have divideSum (f : Raw n → ℝ) :
        (∑ i, f i) / Real.log 2 = ∑ i, f i / Real.log 2 := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    simp only [sub_div, divideSum, mul_div_assoc, conv, mul_neg,
      Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    change -(m y * bits (m y)) - -_ = _ - m y * bits (m y)
    ring
  unfold mutualInfoBits expectedLogRatio
  change sumWords n (fun y => (Real.negMulLog (m y) - ∑ x, p x * Real.negMulLog (w x y)) / Real.log 2) = _
  simp only [term, sumWords_sum, sumWords_smul]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  simpa only [w, m, List.length_ofFn] using
    sum_row_mul d r (List.ofFn x) (fun y => bits (w x y) - bits (m y))

private theorem binMass_pos {d r : ℝ} (hd : 0 < d) (hr : 0 < r)
    {k n : Nat} (hk : k ≤ n) : 0 < binMass d r n k := by
  rw [← row_replicate d r n k false]
  apply (row_pos_iff_sublist d r hd hr _ _).mpr
  exact List.sublist_replicate_iff.mpr ⟨k, hk, rfl⟩

private theorem expect_sub (d r : ℝ) (x : Word) (f g : Word → ℝ) :
    expect d r x (fun y => f y - g y) = expect d r x f - expect d r x g := by
  induction x generalizing f g with
  | nil => rfl
  | cons b x ih =>
    simp only [expect, ih]
    ring

/-- TIT equation (7), ISIT equation (4), for the actual unmarked binary deletion
channel, arbitrary finite input laws, and a strictly positive cylinder reference.
`hnorm` and `hcons` give the probability reference its cylinder-law semantics.
The identity uses the probability of the binomial length inside the KL and adds
its entropy on the right. All logarithms are in bits. -/
theorem information_radius {n : Nat} {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (p : Raw n → ℝ) (_hp : ∀ x, 0 ≤ p x) (hpsum : ∑ x, p x = 1)
    (Q : Word → ℝ) (hQ : ∀ y, 0 < Q y)
    (_hnorm : Q [] = 1) (_hcons : ∀ w, Q w = Q (w ++ [false]) + Q (w ++ [true])) :
    mutualInfoBits d (1-d) p =
      (∑ x, p x * rowScore d (1-d) Q (List.ofFn x)) +
      lengthEntropy d (1-d) n -
      divergenceBits n (outputMass d (1-d) p)
        (fun y => binMass d (1-d) n y.length * Q y) := by
  rw [mutualInfoBits_eq_expectedLogRatio]
  let r := 1-d
  let m := outputMass d r p
  let b := binMass d r n
  let L := countExpect d r n (fun k => bits (b k))
  change (∑ x, p x * expect d r (List.ofFn x) (fun y => bits (row d r (List.ofFn x) y) - bits (m y))) =
    (∑ x, p x * rowScore d r Q (List.ofFn x)) + (-L) -
    sumWords n (fun y => m y * (bits (m y) - bits (b y.length * Q y)))
  rw [sum_outputMass_mul]
  have per (x : Raw n) :
      expect d r (List.ofFn x) (fun y => bits (row d r (List.ofFn x) y) - bits (m y)) =
      rowScore d r Q (List.ofFn x) - L -
      expect d r (List.ofFn x) (fun y => bits (m y) - bits (b y.length * Q y)) := by
    have lengthPart : expect d r (List.ofFn x) (fun y => bits (b y.length)) = L := by
      simpa only [List.length_ofFn] using expect_length d r (List.ofFn x) (fun k => bits (b k))
    have hsplit :
        expect d r (List.ofFn x) (fun y => bits (b y.length * Q y)) =
          expect d r (List.ofFn x) (fun y => bits (b y.length)) +
          expect d r (List.ofFn x) (fun y => bits (Q y)) := by
      rw [← expect_add]
      apply expect_congr_sublist
      intro y hy
      have hk : y.length ≤ n := by simpa only [List.length_ofFn] using hy.length_le
      exact bits_mul (binMass_pos hd (by dsimp [r]; linarith) hk).ne' (hQ y).ne'
    unfold rowScore
    simp only [expect_sub, hsplit, lengthPart]
    ring
  simp only [per, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpsum, one_mul]
  ring

/-- The fixed-offset false-pass estimate of TIT V.2. The finite index set
is the set of words of a chosen length. `v` may be a subdistribution, as
when an outward word extends beyond a fixed endpoint. -/
theorem fixed_offset_false_pass {ι : Type} [DecidableEq ι] (words : Finset ι)
    (v q w : ι → ℝ) (K t : ℝ) (hK : 0 ≤ K) (ht : 0 < t)
    (hdom : ∀ i ∈ words, v i ≤ K * q i)
    (hw : ∀ i ∈ words, 0 ≤ w i) (hrow : ∑ i ∈ words, w i ≤ 1) :
    t * (∑ i ∈ words.filter (fun i => t * q i ≤ w i), v i) ≤ K := by
  classical
  let accepted := words.filter (fun i => t * q i ≤ w i)
  have term (i : ι) (hi : i ∈ accepted) : t*v i ≤ K*w i := by
    obtain ⟨hiw, hp⟩ := Finset.mem_filter.mp hi
    calc
      t * v i ≤ t * (K * q i) := mul_le_mul_of_nonneg_left (hdom i hiw) ht.le
      _ = K * (t * q i) := by ring
      _ ≤ K * w i := mul_le_mul_of_nonneg_left hp hK
  have sw : ∑ i ∈ accepted, w i ≤ ∑ i ∈ words, w i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      (fun i hi _ => hw i hi)
  calc
    _ = ∑ i ∈ accepted, t*v i := Finset.mul_sum ..
    _ ≤ ∑ i ∈ accepted, K*w i := Finset.sum_le_sum term
    _ = K * ∑ i ∈ accepted, w i := (Finset.mul_sum ..).symm
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left (sw.trans hrow) hK
    _ = K := mul_one _

end BDC.Information

namespace BDC.EditCost

open scoped BigOperators

noncomputable def push {X Y : Type*} [Fintype X] (p : X → ℝ) (T : X → Y → ℝ) (y : Y) : ℝ :=
  ∑ x, p x * T x y

/-- Finite relative entropy (nats). The positive reference is restricted to its support. -/
noncomputable def kl {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  ∑ x, p x * (Real.log (p x) - Real.log (q x))

private theorem sum_divide {X : Type*} [Fintype X] (f : X → ℝ) (d : ℝ) :
    (∑ x, f x) / d = ∑ x, f x / d := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem perspective (a b : ℝ) (hb : 0 < b) :
    -(b * Real.negMulLog (a/b)) = a * (Real.log a - Real.log b) := by
  by_cases ha : a = 0
  · simp [ha]
  simp only [Real.negMulLog, Real.log_div ha hb.ne']
  field_simp

/-- Finite data processing, including zero source probabilities and zero transition
probabilities. The input and output types may be restricted to the reference support. -/
theorem finite_data_processing {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : X → ℝ) (T : X → Y → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (ht : ∀ x y, 0 ≤ T x y) (hst : ∀ x, ∑ y, T x y = 1)
    (hqt : ∀ y, 0 < push q T y) : kl (push p T) (push q T) ≤ kl p q := by
  classical
  have one (y : Y) : push p T y * (Real.log (push p T y) - Real.log (push q T y)) ≤
      ∑ x, T x y * (p x * (Real.log (p x) - Real.log (q x))) := by
    let B := push q T y
    have Bpos : 0 < B := hqt y
    let w (x : X) := q x * T x y / B
    have hw (x : X) : 0 ≤ w x := div_nonneg (mul_nonneg (hq x).le (ht x y)) Bpos.le
    have hw1 : ∑ x, w x = 1 := by
      change ∑ x, (q x * T x y / B) = 1
      rw [← sum_divide]
      exact div_self Bpos.ne'
    have hmean : ∑ x, w x * (p x / q x) = push p T y / B := by
      unfold push
      rw [sum_divide]
      apply Finset.sum_congr rfl
      intro x _
      dsimp [w]
      field_simp [(hq x).ne']
    have hJ := Real.concaveOn_negMulLog.le_map_sum
      (fun x _ => hw x) hw1 (fun x _ => show 0 ≤ p x / q x from div_nonneg (hp x) (hq x).le)
    simp only [smul_eq_mul, hmean] at hJ
    have h := mul_le_mul_of_nonneg_left hJ Bpos.le
    rw [← perspective _ _ Bpos]
    apply le_trans (neg_le_neg h)
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← perspective _ _ (hq x)]
    dsimp [w]
    apply le_of_eq
    field_simp
  calc
    _ ≤ ∑ y, ∑ x, T x y * (p x * (Real.log (p x) - Real.log (q x))) := Finset.sum_le_sum (fun y _ => one y)
    _ = kl p q := by
      rw [Finset.sum_comm]
      unfold kl
      simp only [← Finset.sum_mul, hst, one_mul]



/-- The factor retained for the original word, before adding arrivals. -/
noncomputable def stay {X : Type*} [DecidableEq X] (J : Finset X) (θ : ℝ) (x : X) : ℝ :=
  if x ∈ J then 1-θ else 1

/-- Move a J word with propensity θ and resample among K words according
to U. The unedited part is an atom at the original entire raw word. -/
noncomputable def editKernel {X : Type*} [DecidableEq X]
    (J : Finset X) (θ : ℝ) (U : X → X → ℝ) (x y : X) : ℝ :=
  (if y = x then stay J θ x else 0) + (if x ∈ J then θ * U x y else 0)

theorem edit_nonneg {X : Type*} [DecidableEq X] (J : Finset X) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (U : X → X → ℝ) (hu : ∀ x y, 0 ≤ U x y)
    (x y : X) : 0 ≤ editKernel J θ U x y := by
  unfold editKernel stay
  split_ifs <;> first | positivity | linarith | exact add_nonneg (by linarith) (mul_nonneg hθ (hu ..))

theorem edit_normalized {X : Type*} [Fintype X] [DecidableEq X]
    (J : Finset X) (θ : ℝ) (U : X → X → ℝ) (hu : ∀ x ∈ J, ∑ y, U x y = 1)
    (x : X) : ∑ y, editKernel J θ U x y = 1 := by
  simp only [editKernel, Finset.sum_add_distrib, Finset.sum_ite_irrel, ← Finset.mul_sum]
  by_cases hx : x ∈ J <;> simp [hx, stay, hu]

private theorem push_edit {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → ℝ) (J : Finset X) (θ : ℝ) (U : X → X → ℝ) (y : X) :
    push p (editKernel J θ U) y =
      p y * stay J θ y + θ * ∑ x ∈ J, p x * U x y := by
  simp only [push, editKernel, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem targetMass {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → ℝ) (J K : Finset X) (hd : Disjoint J K) (θ : ℝ) (U : X → X → ℝ)
    (hu : ∀ x ∈ J, ∑ y ∈ K, U x y = 1) :
    ∑ y ∈ K, push p (editKernel J θ U) y =
      (∑ y ∈ K, p y) + θ * ∑ x ∈ J, p x := by
  simp only [push_edit, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro y hy
    simp [stay, show y ∉ J from fun hj => Finset.disjoint_left.mp hd hj hy]
  · congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.mul_sum, hu x hx, mul_one]

/-- A one-step upper bound from reference arrival probabilities. The current
law p may have arbitrary dependence among cells. Its target marginal merely
has to equal pK and its source marginal pJ, as for an unvisited cell. -/
theorem one_edit_cost_refined {X : Type*} [Fintype X] [DecidableEq X]
    (p q : X → ℝ) (J K : Finset X) (hd : Disjoint J K)
    (U : X → X → ℝ) {θ c ε pJ pK : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (hc : 0 ≤ c) (hpK : 0 < pK)
    (hcap : θ * pJ ≤ ε * pK)
    (hJ : ∑ x ∈ J, p x = pJ) (hK : ∑ x ∈ K, p x = pK)
    (hu : ∀ x y, 0 ≤ U x y)
    (hUone : ∀ x ∈ J, ∑ y ∈ K, U x y = 1)
    (hSupp : ∀ x ∈ J, ∀ y, y ∉ K → U x y = 0)
    (harrive : ∀ y ∈ K, ∑ x ∈ J, q x * U x y ≤ (c * pJ / pK) * q y) :
    kl (push p (editKernel J θ U)) q ≤ kl p q + (c * (1+ε)-1+θ) * θ * pJ := by
  classical
  let T := editKernel J θ U
  have ht := edit_nonneg J hθ hθ' U hu
  have up : ∀ y, 0 ≤ push p T y := fun y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (ht x y)
  have stpos (x : X) : 0 < stay J θ x := by
    unfold stay
    split <;> linarith
  have qtpos (y : X) : 0 < push q T y := by
    rw [show T = editKernel J θ U from rfl, push_edit]
    exact add_pos_of_pos_of_nonneg (mul_pos (hq y) (stpos y))
      (mul_nonneg hθ (Finset.sum_nonneg fun i _ => mul_nonneg (hq i).le (hu i y)))
  have ones (x : X) (hx : x ∈ J) : ∑ y, U x y = 1 := by
    rw [← hUone x hx]
    exact (Finset.sum_subset (Finset.subset_univ K) (fun y _ hy => hSupp x hx y hy)).symm
  have dpi := finite_data_processing p q T hp hq ht (edit_normalized J θ U ones) qtpos
  let cost := θ * (c * pJ / pK)
  have hjnon : 0 ≤ pJ := hJ ▸ Finset.sum_nonneg (fun i _ => hp i)
  have co : 0 ≤ cost := mul_nonneg hθ (div_nonneg (mul_nonneg hc hjnon) hpK.le)
  have off (μ : X → ℝ) (y : X) (hy : y ∉ K) : push μ T y = μ y * stay J θ y := by
    rw [show T = editKernel J θ U from rfl, push_edit]
    simp [Finset.sum_eq_zero (s:=J) (f:=fun x=>μ x*U x y) (fun x hx=>by rw [hSupp x hx y hy,mul_zero])]
  have hlog (y : X) :
      Real.log (push q T y) - Real.log (q y) ≤ (if y ∈ K then cost else 0) - (if y ∈ J then θ else 0) := by
    rw [← Real.log_div (qtpos y).ne' (hq y).ne']
    by_cases hy : y ∈ K
    · simp only [hy, show y ∉ J from fun j=>Finset.disjoint_left.mp hd j hy, ↓reduceIte,sub_zero]
      have hstay : stay J θ y = 1 := by
        simp [stay, show y ∉ J from fun hj => Finset.disjoint_left.mp hd hj hy]
      have hratio : push q T y / q y ≤ 1 + cost := by
        apply (div_le_iff₀ (hq y)).mpr
        rw [show T = editKernel J θ U from rfl, push_edit, hstay, mul_one]
        calc
          _ ≤ q y + θ * ((c * pJ / pK) * q y) :=
            add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (harrive y hy) hθ)
          _ = (1 + cost) * q y := by dsimp [cost]; ring
      exact (Real.log_le_log (div_pos (qtpos y) (hq y)) hratio).trans
        (by simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + cost by linarith))
    · rw [off q y hy, mul_div_cancel_left₀ _ (hq y).ne']
      by_cases hj : y ∈ J
      · simpa only [stay,hj,hy,if_true,if_false,zero_sub,sub_sub_cancel_left] using
          Real.log_le_sub_one_of_pos (show 0<1-θ by linarith)
      · simp [stay,hj,hy]
  have hterm (y : X) : push p T y * (Real.log (push p T y) - Real.log (q y)) ≤
      push p T y * (Real.log (push p T y) - Real.log (push q T y)) +
      (if y ∈ K then push p T y * cost else 0) - (if y ∈ J then push p T y * θ else 0) := by
    have hh := mul_le_mul_of_nonneg_left (hlog y) (up y)
    simp only [mul_sub,mul_ite,mul_zero] at hh
    linarith
  have source : (∑ y ∈ J, push p T y) = pJ*(1-θ) := by
    rw [←hJ,Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy=>by
      rw [off p y (fun h=>Finset.disjoint_left.mp hd hy h),stay,if_pos hy]
  have htarget := targetMass p J K hd θ U hUone
  rw [hK, hJ] at htarget
  change (∑ y ∈ K, push p T y) = pK + θ*pJ at htarget
  have hfinal : (pK + θ * pJ) * cost ≤ c * (1+ε) * θ * pJ := by
    calc
      _ ≤ ((1+ε) * pK) * cost :=
        mul_le_mul_of_nonneg_right (by linarith) co
      _ = c * (1+ε) * θ * pJ := by dsimp [cost]; field_simp
  calc
    _ ≤ ∑ y, (push p T y * (Real.log (push p T y) - Real.log (push q T y)) +
          (if y ∈ K then push p T y * cost else 0) - (if y ∈ J then push p T y * θ else 0)) :=
      Finset.sum_le_sum (fun y _ => hterm y)
    _ = kl (push p T) (push q T) + (pK + θ*pJ)*cost - pJ*(1-θ)*θ := by
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_filter,
        Finset.filter_mem_eq_inter,Finset.univ_inter,←Finset.sum_mul,htarget,source,kl]
    _ ≤ _ := by linarith

private theorem coarse_cost {D old c θ ε pJ : ℝ} (hθ : 0≤θ) (ht : θ<1) (hj : 0≤pJ)
    (h : D ≤ old + (c*(1+ε)-1+θ)*θ*pJ) : D ≤ old + c*(1+ε)*θ*pJ := by
  apply h.trans
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hθ) hj

theorem one_edit_cost {X : Type*} [Fintype X] [DecidableEq X]
    (p q : X → ℝ) (J K : Finset X) (hd : Disjoint J K)
    (U : X → X → ℝ) {θ c ε pJ pK : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (hc : 0 ≤ c) (hpK : 0 < pK)
    (hcap : θ * pJ ≤ ε * pK)
    (hJ : ∑ x ∈ J, p x = pJ) (hK : ∑ x ∈ K, p x = pK)
    (hu : ∀ x y, 0 ≤ U x y)
    (hUone : ∀ x ∈ J, ∑ y ∈ K, U x y = 1)
    (hSupp : ∀ x ∈ J, ∀ y, y ∉ K → U x y = 0)
    (harrive : ∀ y ∈ K, ∑ x ∈ J, q x * U x y ≤ (c * pJ / pK) * q y) :
    kl (push p (editKernel J θ U)) q ≤ kl p q + c * (1+ε) * θ * pJ := by
  apply coarse_cost hθ hθ' (hJ ▸ Finset.sum_nonneg (fun i _=>hp i))
  exact one_edit_cost_refined p q J K hd U hp hq hθ hθ' hc hpK hcap hJ hK hu hUone hSupp harrive

/-- Reference mass of a core class in a fixed exterior. -/
noncomputable def fiberMass {X E : Type*} [DecidableEq E] (q : X → ℝ)
    (A : Finset X) (ext : X → E) (e : E) : ℝ :=
  ∑ x ∈ A, if ext x = e then q x else 0

/-- Resample the buffers using the reference conditioned on the same exterior
and the target core. X can be the subtype of positive-mass raw words, allowing
arbitrarily many forbidden buffer fillings. -/
noncomputable def buffers {X E : Type*} [DecidableEq E] [DecidableEq X]
    (q : X → ℝ) (K : Finset X) (ext : X → E) (x y : X) : ℝ :=
  if y ∈ K ∧ ext x = ext y then q y / fiberMass q K ext (ext y) else 0

theorem buffers_nonneg {X E : Type*} [DecidableEq E] [DecidableEq X]
    (q : X → ℝ) (hq : ∀ x, 0 < q x) (K : Finset X) (ext : X → E) (x y : X) :
    0 ≤ buffers q K ext x y := by
  unfold buffers
  split
  · apply div_nonneg (hq _).le
    apply Finset.sum_nonneg
    intro i _
    split <;> first | exact (hq i).le | rfl
  · rfl

theorem buffers_one {X E : Type*} [DecidableEq E] [DecidableEq X]
    (q : X → ℝ) (K : Finset X) (ext : X → E) (x : X)
    (h : 0 < fiberMass q K ext (ext x)) :
    ∑ y ∈ K, buffers q K ext x y = 1 := by
  have term (y : X) (hy : y ∈ K) : buffers q K ext x y =
      (if ext y = ext x then q y else 0) * (fiberMass q K ext (ext x))⁻¹ := by
    by_cases he : ext x = ext y
    · simp [buffers, hy, he, div_eq_mul_inv]
    · simp [buffers, hy, he, Ne.symm he]
  rw [Finset.sum_congr rfl term, ← Finset.sum_mul]
  exact mul_inv_cancel₀ h.ne'

private theorem buffers_arrival {X E : Type*} [DecidableEq E] [DecidableEq X]
    (q : X → ℝ) (J K : Finset X) (ext : X → E) {y : X} (hy : y ∈ K) :
    ∑ x ∈ J, q x * buffers q K ext x y =
      fiberMass q J ext (ext y) * (q y / fiberMass q K ext (ext y)) := by
  unfold fiberMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases he : ext x = ext y <;> simp [buffers, fiberMass, hy, he]

/-- TIT VI.B, one supported padded cell. The hypotheses on exterior fibers
are precisely positivity of the target where the old core may occur, and a
uniform upper bound on the conditional odds of J versus K. The proof uses
data processing with the *same* stochastic edit applied to both measures.
The resulting cost is in nats; dividing by log 2 gives the bit cost. -/
theorem buffered_edit_cost_refined {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]
    (p q : X → ℝ) (J K : Finset X) (hd : Disjoint J K) (ext : X → E)
    {θ c ε pJ pK : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (hc : 0 ≤ c) (hpK : 0 < pK)
    (hcap : θ * pJ ≤ ε * pK)
    (hJ : ∑ x ∈ J, p x = pJ) (hK : ∑ x ∈ K, p x = pK)
    (hpossible : ∀ x ∈ J, 0 < fiberMass q K ext (ext x))
    (hodds : ∀ e, fiberMass q J ext e ≤ (c * pJ / pK) * fiberMass q K ext e) :
    kl (push p (editKernel J θ (buffers q K ext))) q ≤ kl p q + (c * (1+ε)-1+θ) * θ * pJ := by
  apply one_edit_cost_refined p q J K hd _ hp hq hθ hθ' hc hpK hcap hJ hK
  · exact buffers_nonneg q hq K ext
  · intro x hx
    exact buffers_one q K ext x (hpossible x hx)
  · intro x _ y hy
    simp [buffers, hy]
  · intro y hy
    rw [buffers_arrival q J K ext hy]
    have pos : 0 < fiberMass q K ext (ext y) := by
      apply lt_of_lt_of_le (hq y)
      have := Finset.single_le_sum (f := fun i => if ext i = ext y then q i else 0)
        (fun i (_ : i ∈ K) => by split <;> first | exact (hq i).le | rfl) hy
      simpa [fiberMass] using this
    calc
      _ ≤ ((c * pJ / pK) * fiberMass q K ext (ext y)) * (q y / fiberMass q K ext (ext y)) :=
        mul_le_mul_of_nonneg_right (hodds _) (div_nonneg (hq y).le pos.le)
      _ = _ := by field_simp


theorem buffered_edit_cost {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]
    (p q : X → ℝ) (J K : Finset X) (hd : Disjoint J K) (ext : X → E)
    {θ c ε pJ pK : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (hc : 0 ≤ c) (hpK : 0 < pK)
    (hcap : θ * pJ ≤ ε * pK)
    (hJ : ∑ x ∈ J, p x = pJ) (hK : ∑ x ∈ K, p x = pK)
    (hpossible : ∀ x ∈ J, 0 < fiberMass q K ext (ext x))
    (hodds : ∀ e, fiberMass q J ext e ≤ (c * pJ / pK) * fiberMass q K ext e) :
    kl (push p (editKernel J θ (buffers q K ext))) q ≤ kl p q + c * (1+ε) * θ * pJ := by
  apply coarse_cost hθ hθ' (hJ ▸ Finset.sum_nonneg (fun i _=>hp i))
  exact buffered_edit_cost_refined p q J K hd ext hp hq hθ hθ' hc hpK hcap hJ hK hpossible hodds

/-- Original-reference mass is nonzero at the exterior of every support point. -/
theorem total_fiber_pos {X E : Type*} [Fintype X] [DecidableEq E]
    (q : X → ℝ) (hq : ∀ x, 0 < q x) (ext : X → E) (x : X) :
    0 < fiberMass q Finset.univ ext (ext x) := by
  apply lt_of_lt_of_le (hq x)
  have := Finset.single_le_sum (f := fun i => if ext i = ext x then q i else 0)
    (fun i (_ : i ∈ Finset.univ) => by split <;> first | exact (hq i).le | rfl) (Finset.mem_univ x)
  simpa [fiberMass] using this

/-- Finite form with exactly the two relevant buffered comparisons from TIT
Lemma 1 and the unchanged marginals of the currently unvisited raw core. -/
theorem buffered_cost_of_comparison_refined {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]
    (p q : X → ℝ) (J K : Finset X) (hd : Disjoint J K) (ext : X → E)
    {θ u ℓ ε : ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (hu : 0 ≤ u) (hℓ : 0 < ℓ)
    (hpK : 0 < ∑ x ∈ K, q x)
    (hcap : θ * (∑ x ∈ J, q x) ≤ ε * (∑ x ∈ K, q x))
    (hJ : ∑ x ∈ J, p x = ∑ x ∈ J, q x) (hK : ∑ x ∈ K, p x = ∑ x ∈ K, q x)
    (hJupper : ∀ e, fiberMass q J ext e ≤ u * (∑ x ∈ J, q x) * fiberMass q Finset.univ ext e)
    (hKlower : ∀ e, ℓ * (∑ x ∈ K, q x) * fiberMass q Finset.univ ext e ≤ fiberMass q K ext e) :
    kl (push p (editKernel J θ (buffers q K ext))) q ≤
      kl p q + ((u/ℓ) * (1+ε)-1+θ) * θ * ∑ x ∈ J, q x := by
  let pJ := ∑ x ∈ J, q x
  let pK := ∑ x ∈ K, q x
  have hnJ : 0 ≤ pJ := Finset.sum_nonneg fun i _ => (hq i).le
  apply buffered_edit_cost_refined p q J K hd ext hp hq hθ hθ' (div_nonneg hu hℓ.le) hpK hcap hJ hK
  · intro x _
    exact lt_of_lt_of_le (mul_pos (mul_pos hℓ hpK) (total_fiber_pos q hq ext x)) (hKlower _)
  · intro e
    calc
      _ ≤ u * pJ * fiberMass q Finset.univ ext e := hJupper e
      _ = (u / ℓ * pJ / pK) * (ℓ * pK * fiberMass q Finset.univ ext e) := by
        field_simp [hℓ.ne', show pK ≠ 0 from hpK.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hKlower e) (div_nonneg (mul_nonneg (div_nonneg hu hℓ.le) hnJ) hpK.le)



theorem buffered_cost_of_comparison {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]
    (p q : X → ℝ) (J K : Finset X) (hd : Disjoint J K) (ext : X → E)
    {θ u ℓ ε : ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (hu : 0 ≤ u) (hℓ : 0 < ℓ)
    (hpK : 0 < ∑ x ∈ K, q x)
    (hcap : θ * (∑ x ∈ J, q x) ≤ ε * (∑ x ∈ K, q x))
    (hJ : ∑ x ∈ J, p x = ∑ x ∈ J, q x) (hK : ∑ x ∈ K, p x = ∑ x ∈ K, q x)
    (hJupper : ∀ e, fiberMass q J ext e ≤ u * (∑ x ∈ J, q x) * fiberMass q Finset.univ ext e)
    (hKlower : ∀ e, ℓ * (∑ x ∈ K, q x) * fiberMass q Finset.univ ext e ≤ fiberMass q K ext e) :
    kl (push p (editKernel J θ (buffers q K ext))) q ≤
      kl p q + (u/ℓ) * (1+ε) * θ * ∑ x ∈ J, q x := by
  apply coarse_cost hθ hθ' (Finset.sum_nonneg (fun i _=>(hq i).le))
  exact buffered_cost_of_comparison_refined p q J K hd ext hp hq hθ hθ' hu hℓ hpK hcap hJ hK hJupper hKlower

open scoped BigOperators

/-- All input and output words of one edit have the same raw exterior. -/
theorem buffers_preserve_ext {X E : Type*} [DecidableEq X] [DecidableEq E]
    (q : X → ℝ) (J K : Finset X) (ext : X → E) (θ : ℝ)
    (x y : X) (hdiff : ext x ≠ ext y) :
    editKernel J θ (buffers q K ext) x y = 0 := by
  have hxy : y ≠ x := fun h => hdiff (by rw [h])
  simp [editKernel, buffers, hdiff, hxy]

/-- Every event determined by the exterior has exactly the same probability
after an edit. This includes both core labels of each still-unvisited cell
on a disjoint grid. -/
theorem exterior_mass_preserved {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]
    (p q : X → ℝ) (J K A : Finset X) (ext : X → E) (θ : ℝ)
    (hpossible : ∀ x ∈ J, 0 < fiberMass q K ext (ext x))
    (hmeas : ∀ x y, ext x = ext y → (x ∈ A ↔ y ∈ A)) :
    ∑ y ∈ A, push p (editKernel J θ (buffers q K ext)) y = ∑ x ∈ A, p x := by
  let T := editKernel J θ (buffers q K ext)
  have st : ∀ x, ∑ y, T x y = 1 := by
    apply edit_normalized
    intro x hx
    rw [← buffers_one q K ext x (hpossible x hx)]
    apply Eq.symm
    apply Finset.sum_subset (Finset.subset_univ K)
    intro y _ hy
    simp [buffers, hy]
  have restrictA (x : X) : ∑ y ∈ A, T x y = if x ∈ A then 1 else 0 := by
    by_cases hx : x ∈ A
    · simp only [hx, ↓reduceIte]
      rw [← st x]
      apply Finset.sum_subset (Finset.subset_univ A)
      intro y _ hy
      exact buffers_preserve_ext q J K ext θ x y (fun he => hy ((hmeas x y he).mp hx))
    · simp only [hx, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro y hy
      exact buffers_preserve_ext q J K ext θ x y (fun he => hx ((hmeas x y he).mpr hy))
  change ∑ y ∈ A, ∑ x, p x * T x y = _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, restrictA, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

structure Cell (X E : Type*) where
  source : Finset X
  target : Finset X
  exterior : X → E

/-- The order on the grid is explicit: visit the head first and recurse. -/
noncomputable def sweep {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]
    (q : X → ℝ) (θ : ℝ) : List (Cell X E) → (X → ℝ) → X → ℝ
  | [], p => p
  | c :: tail, p => sweep q θ tail
      (push p (editKernel c.source θ (buffers q c.target c.exterior)))

/-- The two core labels of a later cell can be read from the earlier cell's exterior. -/
def separate {X E : Type*} (a b : Cell X E) : Prop :=
  ∀ x y, a.exterior x = a.exterior y →
    (x ∈ b.source ↔ y ∈ b.source) ∧ (x ∈ b.target ↔ y ∈ b.target)

/-- The finite probability statements furnished by a two-sided buffered
comparison on one cell. They involve the reference q alone. -/
structure Compared {X E : Type*} [Fintype X] [DecidableEq E] (q : X → ℝ)
    (θ u ℓ ε : ℝ) (c : Cell X E) : Prop where
  disjoint : Disjoint c.source c.target
  target_pos : 0 < ∑ x ∈ c.target, q x
  cap : θ * (∑ x ∈ c.source, q x) ≤ ε * (∑ x ∈ c.target, q x)
  upper : ∀ e, fiberMass q c.source c.exterior e ≤
    u * (∑ x ∈ c.source, q x) * fiberMass q Finset.univ c.exterior e
  lower : ∀ e, ℓ * (∑ x ∈ c.target, q x) * fiberMass q Finset.univ c.exterior e ≤
    fiberMass q c.target c.exterior e

noncomputable def editBudget {X E : Type*} (q : X → ℝ) (θ u ℓ ε : ℝ) (cells : List (Cell X E)) : ℝ :=
  (cells.map fun c => (u / ℓ) * (1+ε) * θ * ∑ x ∈ c.source, q x).sum

private theorem sweep_bound_from {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]
    (p q : X → ℝ) {θ u ℓ ε α : ℝ} (hα : u/ℓ*(1+ε)-1+θ≤α)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (hu : 0 ≤ u) (hℓ : 0 < ℓ)
    (cells : List (Cell X E)) (sep : cells.Pairwise separate)
    (comp : ∀ c ∈ cells, Compared q θ u ℓ ε c)
    (marginal : ∀ c ∈ cells,
      (∑ x ∈ c.source, p x) = ∑ x ∈ c.source, q x ∧
      (∑ x ∈ c.target, p x) = ∑ x ∈ c.target, q x) :
    kl (sweep q θ cells p) q ≤ kl p q + (cells.map fun c=>α*θ*∑x∈c.source,q x).sum := by
  induction cells generalizing p with
  | nil => simp [sweep]
  | cons c tail ih =>
    let T := editKernel c.source θ (buffers q c.target c.exterior)
    let p' := push p T
    obtain ⟨hsep, htail⟩ := List.pairwise_cons.mp sep
    have hc := comp c (by simp)
    obtain ⟨hJ,hK⟩ := marginal c (by simp)
    have hpos : ∀ x ∈ c.source, 0 < fiberMass q c.target c.exterior (c.exterior x) := by
      intro x _
      exact lt_of_lt_of_le (mul_pos (mul_pos hℓ hc.target_pos) (total_fiber_pos q hq c.exterior x)) (hc.lower _)
    have hstep := buffered_cost_of_comparison_refined p q c.source c.target hc.disjoint c.exterior hp hq
      hθ hθ' hu hℓ hc.target_pos hc.cap hJ hK hc.upper hc.lower
    have hp' : ∀ y, 0 ≤ p' y := fun y => Finset.sum_nonneg fun x _ =>
      mul_nonneg (hp x) (edit_nonneg _ hθ hθ' _ (buffers_nonneg q hq _ _) x y)
    have hm : ∀ b ∈ tail,
        (∑ x ∈ b.source, p' x) = ∑ x ∈ b.source, q x ∧
        (∑ x ∈ b.target, p' x) = ∑ x ∈ b.target, q x := by
      intro b hb
      obtain ⟨hs,ht⟩ := marginal b (List.mem_cons_of_mem _ hb)
      exact ⟨(exterior_mass_preserved p q _ _ _ _ _ hpos
        (fun x y he => (hsep b hb x y he).1)).trans hs,
        (exterior_mass_preserved p q _ _ _ _ _ hpos (fun x y he => (hsep b hb x y he).2)).trans ht⟩
    have hb := ih p' hp' htail (fun b h => comp b (List.mem_cons_of_mem _ h)) hm
    dsimp only [sweep]
    apply hb.trans
    have hk : kl p' q ≤ kl p q + α*θ*∑ x∈c.source,q x :=
      hstep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα hθ)
        (Finset.sum_nonneg fun x _=>(hq x).le)))
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- TIT VI.B, total relative entropy after a finite sequential sweep. If every
source core has probability pJ, this is k (u/ℓ)(1+ε)θpJ nats. The proof
derives the unchanged marginals at subsequent stages from exterior measurability. -/
theorem sequential_edit_cost {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]
    (q : X → ℝ) {θ u ℓ ε : ℝ} (hq : ∀ x, 0 < q x)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (hu : 0 ≤ u) (hℓ : 0 < ℓ)
    (cells : List (Cell X E)) (sep : cells.Pairwise separate)
    (comp : ∀ c ∈ cells, Compared q θ u ℓ ε c) :
    kl (sweep q θ cells q) q ≤ editBudget q θ u ℓ ε cells := by
  simpa [kl,editBudget] using sweep_bound_from q q (α:=u/ℓ*(1+ε)) (by linarith) (fun x => (hq x).le) hq hθ hθ' hu hℓ cells sep comp
    (fun _ _ => ⟨rfl,rfl⟩)


/-- The extra raw KL in nats after a full unmarked sweep, with the
outgoing source-mass term retained at every step. -/
theorem sequential_edit_refined {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]
    (q : X → ℝ) {θ u ℓ ε : ℝ} (hq : ∀ x, 0 < q x)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (hu : 0 ≤ u) (hℓ : 0 < ℓ)
    (cells : List (Cell X E)) (sep : cells.Pairwise separate)
    (comp : ∀ c ∈ cells, Compared q θ u ℓ ε c) :
    kl (sweep q θ cells q) q ≤
      (cells.map fun c=>(u/ℓ*(1+ε)-1+θ)*θ*∑ x∈c.source,q x).sum := by
  simpa only [kl,sub_self,mul_zero,Finset.sum_const_zero,zero_add] using
    sweep_bound_from q q le_rfl (fun x=>(hq x).le) hq hθ hθ' hu hℓ cells sep comp (fun _ _=>⟨rfl,rfl⟩)

/-- TIT p.14. A comparison ratio within L*epsilon of one gives a uniform
extra divergence of at most (2+2L)*epsilon per expected changed cell.
The equality of the current and original marginals is proved inside the
sequential-sweep argument. -/
theorem sequential_edit_small {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]
    (q : X → ℝ) {θ u ℓ ε L pJ : ℝ} (hq : ∀ x, 0 < q x)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (hθε : θ≤ε) (hε : ε≤1)
    (hu : 0 ≤ u) (hℓ : 0 < ℓ) (hL : 0≤L) (close : u/ℓ≤1+L*ε)
    (cells : List (Cell X E)) (sep : cells.Pairwise separate)
    (comp : ∀ c ∈ cells, Compared q θ u ℓ ε c)
    (common : ∀ c∈cells, ∑x∈c.source,q x=pJ) :
    kl (sweep q θ cells q) q ≤ (2+2*L)*ε*cells.length*θ*pJ := by
  have ep : 0≤ε := hθ.trans hθε
  have coef : u/ℓ*(1+ε)-1+θ ≤ (2+2*L)*ε := by
    have b := mul_le_mul_of_nonneg_right close (show 0≤1+ε by linarith)
    nlinarith only [b,hθε,mul_le_mul_of_nonneg_left hε (mul_nonneg hL ep)]
  have bound := sweep_bound_from q q coef (fun x=>(hq x).le) hq hθ hθ' hu hℓ cells sep comp (fun _ _=>⟨rfl,rfl⟩)
  have ex : (cells.map (fun c=>(2+2*L)*ε*θ*∑x∈c.source,q x)) =
      cells.map (fun _=>(2+2*L)*ε*θ*pJ) := List.map_congr_left fun c hc => by rw [common c hc]
  rw [ex] at bound
  simpa only [kl,sub_self,mul_zero,Finset.sum_const_zero,zero_add,List.map_const',List.sum_replicate,nsmul_eq_mul,
    mul_comm,mul_left_comm,mul_assoc] using bound

end BDC.EditCost
