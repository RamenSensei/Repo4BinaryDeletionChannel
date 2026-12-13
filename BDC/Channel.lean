import Std

/-! Finite binary deletion channel, defined on unmarked output words.

The identities are polynomial in the delete and retain weights `d,r`.
They are proved over an arbitrary commutative semiring, for specialization
to nonnegative weights of total mass one. No infinite process or capacity
claim is needed in this module.
-/

namespace BDC.Channel

open Lean.Grind

abbrev Word := List Bool

variable {S : Type} [CommSemiring S]

/-- Expectation of an output-word statistic. Each raw site contributes an
independent delete or retain decision. The statistic sees only the subsequence. -/
def expect (d r : S) : Word → (Word → S) → S
  | [], f => f []
  | b :: x, f => d * expect d r x f + r * expect d r x (fun y => f (b :: y))

/-- The probability of a specific unmarked output, summing every mask that produces it. -/
def row (d r : S) (x y : Word) : S :=
  expect d r x (fun z => if z = y then 1 else 0)

theorem expect_const (d r : S) (h : d + r = 1) (x : Word) (c : S) :
    expect d r x (fun _ => c) = c := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [expect, ih, ← Semiring.right_distrib, h, Semiring.one_mul]

theorem expect_zero (d r : S) (x : Word) :
    expect d r x (fun _ => 0) = 0 := by
  induction x with
  | nil => rfl
  | cons b x ih => simp only [expect, ih, Semiring.mul_zero, Semiring.add_zero]

theorem expect_add (d r : S) (x : Word) (f g : Word → S) :
    expect d r x (fun y => f y + g y) = expect d r x f + expect d r x g := by
  induction x generalizing f g with
  | nil => rfl
  | cons b x ih =>
    simp only [expect]
    rw [ih f g, ih (fun y => f (b :: y)) (fun y => g (b :: y))]
    grind

theorem expect_mul_right (d r : S) (x : Word) (f : Word → S) (c : S) :
    expect d r x (fun y => f y * c) = expect d r x f * c := by
  induction x generalizing f with
  | nil => rfl
  | cons b x ih =>
    simp only [expect]
    rw [ih f, ih (fun y => f (b :: y))]
    grind

/-- Concatenating raw blocks gives two independent deletion experiments.
The observable is applied after concatenating the two outputs. -/
theorem expect_append (d r : S) (x z : Word) (f : Word → S) :
    expect d r (x ++ z) f =
      expect d r x (fun u => expect d r z (fun v => f (u ++ v))) := by
  induction x generalizing f with
  | nil => rfl
  | cons b x ih =>
    simp only [List.cons_append, expect]
    rw [ih f, ih (fun y => f (b :: y))]

/-- Only subsequences of the input can affect a channel expectation. -/
theorem expect_congr_sublist (d r : S) (x : Word) (f g : Word → S)
    (h : ∀ y, y.Sublist x → f y = g y) : expect d r x f = expect d r x g := by
  induction x generalizing f g with
  | nil => exact h [] (.slnil)
  | cons b x ih =>
    simp only [expect]
    rw [ih f g (fun y hy => h y (hy.cons b)),
        ih (fun y => f (b :: y)) (fun y => g (b :: y))
          (fun y hy => h (b :: y) (hy.cons_cons b))]

theorem row_zero_of_not_sublist (d r : S) (x y : Word) (h : ¬ y.Sublist x) :
    row d r x y = 0 := by
  unfold row
  apply Eq.trans (b := expect d r x (fun _ => 0))
  · apply expect_congr_sublist
    intro z hz
    have hzy : z ≠ y := fun e => h (e ▸ hz)
    simp [hzy]
  · exact expect_zero d r x

/-- Sum over each binary word of length at most `n` exactly once:
the empty word, words starting with zero, and words starting with one. -/
def sumWords : Nat → (Word → S) → S
  | 0, f => f []
  | n+1, f => f [] + sumWords n (fun y => f (false :: y)) +
                      sumWords n (fun y => f (true :: y))

theorem sumWords_zero (n : Nat) : sumWords n (fun _ => (0:S)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumWords, ih, Semiring.add_zero]

theorem sumWords_singleton (n : Nat) (z : Word) (f : Word → S) (hz : z.length ≤ n) :
    sumWords n (fun y => if z = y then f y else 0) = f z := by
  induction n generalizing z f with
  | zero =>
    cases z with
    | nil => simp [sumWords]
    | cons b z => simp at hz
  | succ n ih =>
    cases z with
    | nil => simp [sumWords, sumWords_zero, Semiring.add_zero]
    | cons b z =>
      have hz' : z.length ≤ n := by simpa using hz
      cases b with
      | false =>
        simp only [sumWords, List.cons_ne_nil, ↓reduceIte, List.cons.injEq, true_and,
          Bool.false_eq_true, false_and, sumWords_zero, Semiring.add_zero]
        rw [ih z (fun y => f (false :: y)) hz']
        grind
      | true =>
        simp only [sumWords, List.cons_ne_nil, ↓reduceIte, List.cons.injEq, true_and,
          Bool.true_eq_false, false_and, sumWords_zero, Semiring.add_zero]
        rw [ih z (fun y => f (true :: y)) hz']
        grind

theorem sumWords_expect (n : Nat) (d r : S) (x : Word) (f : Word → Word → S) :
    sumWords n (fun y => expect d r x (fun z => f y z)) =
      expect d r x (fun z => sumWords n (fun y => f y z)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sumWords]
    rw [ih (fun y z => f (false :: y) z), ih (fun y z => f (true :: y) z)]
    rw [← expect_add, ← expect_add]

/-- The expectation is the dot product of the actual channel row with its
test function over the disjoint union of all possible output lengths. -/
theorem sum_row_mul (d r : S) (x : Word) (f : Word → S) :
    sumWords x.length (fun y => row d r x y * f y) = expect d r x f := by
  unfold row
  have term (y : Word) :
      (expect d r x (fun z => if z = y then 1 else 0)) * f y =
      expect d r x (fun z => if z = y then f y else 0) := by
    rw [← expect_mul_right]
    apply congrArg (expect d r x)
    funext z
    split <;> simp only [Semiring.one_mul, Semiring.zero_mul, *]
  simp only [term]
  rw [sumWords_expect]
  apply expect_congr_sublist
  intro z hz
  exact sumWords_singleton x.length z f hz.length_le

theorem row_normalized (d r : S) (h : d + r = 1) (x : Word) :
    sumWords x.length (row d r x) = 1 := by
  simpa only [Semiring.mul_one, expect_const d r h] using
    sum_row_mul d r x (fun _ => 1)

/-- Full unmarked convolution. All decompositions `u ++ v = y` contribute,
with the two independent row probabilities as factors. -/
theorem row_append (d r : S) (x z y : Word) :
    row d r (x ++ z) y =
      sumWords x.length (fun u => row d r x u *
        sumWords z.length (fun v => row d r z v * (if u ++ v = y then 1 else 0))) := by
  rw [sum_row_mul]
  simp only [sum_row_mul]
  exact expect_append d r x z (fun t => if t = y then 1 else 0)

/-- The i.i.d. Bernoulli survivor-count expectation, independently of letters. -/
def countExpect (d r : S) : Nat → (Nat → S) → S
  | 0, f => f 0
  | n+1, f => d * countExpect d r n f + r * countExpect d r n (fun k => f (k+1))

theorem expect_length (d r : S) (x : Word) (f : Nat → S) :
    expect d r x (fun y => f y.length) = countExpect d r x.length f := by
  induction x generalizing f with
  | nil => rfl
  | cons b x ih =>
    simp only [expect, List.length_cons, countExpect]
    rw [ih f, ih (fun k => f (k+1))]

def binMass (d r : S) (n k : Nat) : S :=
  countExpect d r n (fun j => if j = k then 1 else 0)

theorem row_length_mass (d r : S) (x : Word) (k : Nat) :
    sumWords x.length (fun y => row d r x y * (if y.length = k then 1 else 0)) =
      binMass d r x.length k := by
  rw [sum_row_mul]
  exact expect_length d r x (fun j => if j = k then 1 else 0)

theorem countExpect_zero (d r : S) (n : Nat) :
    countExpect d r n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [countExpect, ih, Semiring.mul_zero, Semiring.add_zero]

theorem binMass_succ_zero (d r : S) (n : Nat) :
    binMass d r (n+1) 0 = d * binMass d r n 0 := by
  simp only [binMass, countExpect, Nat.succ_ne_zero, ↓reduceIte, countExpect_zero,
    Semiring.mul_zero, Semiring.add_zero]

theorem binMass_succ_succ (d r : S) (n k : Nat) :
    binMass d r (n+1) (k+1) = d * binMass d r n (k+1) + r * binMass d r n k := by
  simp only [binMass, countExpect, Nat.add_right_cancel_iff]

/-- A constant raw word produces a constant output, with all randomness in its length
(TIT, section VI.A). -/
theorem row_replicate (d r : S) (n k : Nat) (b : Bool) :
    row d r (List.replicate n b) (List.replicate k b) = binMass d r n k := by
  unfold row binMass
  apply Eq.trans (b := expect d r (List.replicate n b)
    (fun z => if z.length = k then 1 else 0))
  · apply expect_congr_sublist
    intro z hz
    obtain ⟨j, _, rfl⟩ := List.sublist_replicate_iff.mp hz
    simp only [List.length_replicate]
    by_cases h : j = k
    · simp [h]
    · have hne : List.replicate j b ≠ List.replicate k b := by
        intro he
        exact h (by simpa using congrArg List.length he)
      simp [h, hne]
  · simpa only [List.length_replicate] using
      expect_length d r (List.replicate n b) (fun j => if j = k then 1 else 0)

/-- A consistent cylinder function has mass `Q p` on all length-`k`
extensions of `p`, provided the finite output alphabet includes level `k`. -/
theorem sumWords_length_cylinders (Q : Word → S)
    (hQ : ∀ p : Word, Q (p ++ [false]) + Q (p ++ [true]) = Q p)
    (n k : Nat) (p : Word) :
    sumWords n (fun y => if y.length = k then Q (p ++ y) else 0) =
      if k ≤ n then Q p else 0 := by
  induction n generalizing p k with
  | zero =>
    cases k <;> simp [sumWords]
  | succ n ih =>
    cases k with
    | zero => simp [sumWords, sumWords_zero, Semiring.add_zero]
    | succ k =>
      simp only [sumWords, List.length_nil, Nat.zero_ne_add_one, ↓reduceIte,
        List.length_cons, Nat.add_right_cancel_iff, Nat.succ_le_succ_iff]
      have hstep (b : Bool) :
          sumWords n (fun y => if y.length = k then Q (p ++ b :: y) else 0) =
            if k ≤ n then Q (p ++ [b]) else 0 := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih k (p ++ [b])
      rw [hstep, hstep]
      by_cases hk : k ≤ n <;>
        simp only [hk, ↓reduceIte, AddCommMonoid.zero_add, hQ]

/-- TIT equation (1): the length-weighted stationary cylinder reference
has total mass one on the disjoint union of lengths 0 through `n`. -/
theorem reference_normalized (d r : S) (h : d + r = 1) (n : Nat) (Q : Word → S)
    (h0 : Q [] = 1)
    (hQ : ∀ p : Word, Q (p ++ [false]) + Q (p ++ [true]) = Q p) :
    sumWords n (fun y => binMass d r n y.length * Q y) = 1 := by
  let x := List.replicate n false
  have hx : x.length = n := List.length_replicate
  have term (y : Word) : binMass d r n y.length * Q y =
      expect d r x (fun z => if y.length = z.length then Q y else 0) := by
    have hc := expect_length d r x (fun k => if k = y.length then 1 else 0)
    rw [hx] at hc
    unfold binMass
    rw [← hc, ← expect_mul_right]
    apply congrArg (expect d r x)
    funext z
    by_cases hz : y.length = z.length
    · simp [hz, Semiring.one_mul]
    · simp [hz, Ne.symm hz, Semiring.zero_mul]
  simp only [term]
  rw [sumWords_expect]
  apply Eq.trans (b := expect d r x (fun _ => 1))
  · apply expect_congr_sublist
    intro z hz
    have hn : z.length ≤ n := hx ▸ hz.length_le
    simpa only [List.nil_append, hn, ↓reduceIte, h0] using
      sumWords_length_cylinders Q hQ n z.length []
  · exact expect_const d r h x 1

/-- Product input law with raw bit weights `p` (false) and `q` (true). -/
def iidExpect (p q : S) : Nat → (Word → S) → S
  | 0, f => f []
  | n+1, f => p * iidExpect p q n (fun x => f (false :: x)) +
              q * iidExpect p q n (fun x => f (true :: x))

def iidWord (p q : S) : Word → S
  | [] => 1
  | b :: x => (if b then q else p) * iidWord p q x

theorem iidExpect_linear (p q a b : S) (n : Nat) (f g : Word → S) :
    iidExpect p q n (fun x => a * f x + b * g x) =
      a * iidExpect p q n f + b * iidExpect p q n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [iidExpect]
    rw [ih (fun u => f (false :: u)) (fun u => g (false :: u)),
        ih (fun u => f (true :: u)) (fun u => g (true :: u))]
    grind

theorem countExpect_linear (d r a b : S) (n : Nat) (f g : Nat → S) :
    countExpect d r n (fun k => a * f k + b * g k) =
      a * countExpect d r n f + b * countExpect d r n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [countExpect]
    rw [ih f g, ih (fun k => f (k+1)) (fun k => g (k+1))]
    grind

/-- All input lengths and all bit biases: drawing the Bernoulli survivor count
and then that many i.i.d. bits gives the same output law as deleting from i.i.d. input. -/
theorem iid_after_deletion (p q d r : S) (hpq : p + q = 1) (n : Nat) (f : Word → S) :
    iidExpect p q n (fun x => expect d r x f) =
      countExpect d r n (fun k => iidExpect p q k f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [iidExpect, expect, countExpect]
    rw [iidExpect_linear p q d r n _ _, iidExpect_linear p q d r n _ _]
    rw [ih f, ih (fun u => f (false :: u)), ih (fun u => f (true :: u))]
    rw [countExpect_linear d r p q n]
    have algebra (a b c : S) : p * (a + r * b) + q * (a + r * c) =
        a + r * (p * b + q * c) := by
      calc
        _ = (p + q) * a + r * (p * b + q * c) := by grind
        _ = _ := by rw [hpq, Semiring.one_mul]
    exact algebra _ _ _

theorem iidExpect_zero (p q : S) (n : Nat) :
    iidExpect p q n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iidExpect, ih, Semiring.mul_zero, Semiring.add_zero]

theorem iidExpect_singleton (p q : S) (n : Nat) (y : Word) :
    iidExpect p q n (fun z => if z = y then 1 else 0) =
      if n = y.length then iidWord p q y else 0 := by
  induction n generalizing y with
  | zero =>
    cases y <;> simp [iidExpect, iidWord]
  | succ n ih =>
    cases y with
    | nil =>
      simp [iidExpect, iidExpect_zero, Semiring.mul_zero, Semiring.add_zero]
    | cons b y =>
      cases b <;>
        simp [iidExpect, iidWord, iidExpect_zero, ih, Semiring.mul_zero,
          Semiring.add_zero, AddCommMonoid.zero_add] <;> split <;>
        simp [*, Semiring.mul_zero]

/-- TIT section VI.A's iid marginal identity, including biased bits and all lengths. -/
theorem iid_output_row (p q d r : S) (hpq : p + q = 1) (n : Nat) (y : Word) :
    iidExpect p q n (fun x => row d r x y) = binMass d r n y.length * iidWord p q y := by
  unfold row
  rw [iid_after_deletion p q d r hpq]
  simp only [iidExpect_singleton]
  let x := List.replicate n false
  have hx : x.length = n := List.length_replicate
  have hc := expect_length d r x (fun k => if k = y.length then iidWord p q y else 0)
  have hc' := expect_length d r x (fun k => if k = y.length then 1 else 0)
  rw [hx] at hc hc'
  unfold binMass
  rw [← hc, ← hc', ← expect_mul_right]
  apply congrArg (expect d r x)
  funext z
  split <;> simp [*, Semiring.one_mul, Semiring.zero_mul]

section Ordered
open Std
variable {R : Type} [CommRing R] [LE R] [LT R] [IsPartialOrder R] [LawfulOrderLT R]
  [OrderedRing R]

theorem expect_mono (d r : R) (hd : 0 ≤ d) (hr : 0 ≤ r) (x : Word)
    (f g : Word → R) (h : ∀ z, f z ≤ g z) : expect d r x f ≤ expect d r x g := by
  induction x generalizing f g with
  | nil => exact h []
  | cons b x ih =>
    apply OrderedAdd.add_le_add
    · exact OrderedRing.mul_le_mul_of_nonneg_left (ih f g h) hd
    · exact OrderedRing.mul_le_mul_of_nonneg_left
        (ih (fun u => f (b :: u)) (fun u => g (b :: u)) (fun u => h (b :: u))) hr

theorem expect_nonneg (d r : R) (hd : 0 ≤ d) (hr : 0 ≤ r) (x : Word)
    (f : Word → R) (hf : ∀ z, 0 ≤ f z) : 0 ≤ expect d r x f := by
  have h := expect_mono d r hd hr x (fun _ => 0) f hf
  simpa only [expect_zero] using h

theorem row_nonneg (d r : R) (hd : 0 ≤ d) (hr : 0 ≤ r) (x y : Word) :
    0 ≤ row d r x y := by
  apply expect_nonneg d r hd hr
  intro z
  split
  · exact OrderedRing.zero_le_one
  · exact Std.le_refl _

theorem expect_pos_of_sublist (d r : R) (hd : 0 < d) (hr : 0 < r)
    (x z : Word) (hz : z.Sublist x) (f : Word → R) (hf : ∀ u, 0 ≤ f u) (hp : 0 < f z) :
    0 < expect d r x f := by
  induction hz generalizing f with
  | slnil => exact hp
  | @cons z x b h ih =>
    have hdel := OrderedRing.mul_pos hd (ih f hf hp)
    have hkeep := OrderedRing.mul_nonneg (Std.le_of_lt hr)
      (expect_nonneg d r (Std.le_of_lt hd) (Std.le_of_lt hr) x
        (fun u => f (b :: u)) (fun u => hf (b :: u)))
    apply Std.lt_of_lt_of_le hdel
    simpa only [expect, Semiring.add_zero] using OrderedAdd.add_le_right (d * expect d r x f) hkeep
  | @cons_cons z x b h ih =>
    have hkeep := OrderedRing.mul_pos hr
      (ih (fun u => f (b :: u)) (fun u => hf (b :: u)) hp)
    have hdel := OrderedRing.mul_nonneg (Std.le_of_lt hd)
      (expect_nonneg d r (Std.le_of_lt hd) (Std.le_of_lt hr) x f hf)
    apply Std.lt_of_lt_of_le hkeep
    simpa only [expect, AddCommMonoid.zero_add] using
      OrderedAdd.add_le_left hdel (r * expect d r x (fun u => f (b :: u)))

theorem row_pos_iff_sublist (d r : R) (hd : 0 < d) (hr : 0 < r) (x y : Word) :
    0 < row d r x y ↔ y.Sublist x := by
  constructor
  · intro hp
    by_cases hy : y.Sublist x
    · exact hy
    · rw [row_zero_of_not_sublist d r x y hy] at hp
      exact False.elim (Preorder.lt_irrefl _ hp)
  · intro hy
    apply expect_pos_of_sublist d r hd hr x y hy
    · intro u
      split
      · exact OrderedRing.zero_le_one
      · exact Std.le_refl _
    · simpa using (OrderedRing.zero_lt_one (R := R))

/-- The probability of the unmarked concatenation includes the event that
both separate blocks produce their designated pieces (TIT, section V.A). -/
theorem product_le_row_append (d r : R) (hd : 0 ≤ d) (hr : 0 ≤ r) (x z u v : Word) :
    row d r x u * row d r z v ≤ row d r (x ++ z) (u ++ v) := by
  unfold row
  rw [← expect_mul_right, expect_append]
  apply expect_mono d r hd hr
  intro a
  by_cases ha : a = u
  · subst a
    simp only [↓reduceIte, Semiring.one_mul, List.append_cancel_left_eq]
    exact Std.le_refl _
  · simp only [ha, ↓reduceIte, Semiring.zero_mul]
    apply expect_nonneg d r hd hr
    intro b
    split
    · exact OrderedRing.zero_le_one
    · exact Std.le_refl _

end Ordered

end BDC.Channel
