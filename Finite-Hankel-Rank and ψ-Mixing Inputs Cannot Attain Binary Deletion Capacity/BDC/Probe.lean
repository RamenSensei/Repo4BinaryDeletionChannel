import BDC.Edits

/-! TIT V.1, the unmarked probe likelihood and the separated-chunk Chernoff
estimate. The estimator uses the raw probe and an unmarked candidate
to bound conditional row entropy. The communication decoder sees only the
survivor word and does not run this test. -/
namespace BDC.Probe
open BDC.Channel

abbrev Pair := Word × Word

def inputs (xs : List Pair) : Word := (xs.map Prod.fst).flatten
def outputs (xs : List Pair) : Word := (xs.map Prod.snd).flatten

noncomputable def logScore (d r : ℝ) (Q : Word → ℝ) (p : Pair) : ℝ :=
  Real.log (row d r p.1 p.2) - Real.log (Q p.2)

/-- The test itself is a function only of a raw probe, a candidate output, the
number of short blocks, and the known parameters. The exponent is in nats. -/
def Passes (d r α : ℝ) (Q : Word → ℝ) (m : Nat) (x y : Word) : Prop :=
  Real.exp ((m:ℝ)*α) * Q y ≤ row d r x y

private theorem genuine_sublist (xs : List Pair) (h : ∀ p ∈ xs, p.2.Sublist p.1) :
    (outputs xs).Sublist (inputs xs) := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons p xs ih =>
    exact (h p (by simp)).append (ih (fun q hq => h q (by simp [hq])))

/-- Lower bound for a single genuinely concatenated row in terms of all
realized short-block log scores. The quasi-product charge is m log K (one
extra nonnegative charge relative to the version with m−1). -/
theorem unmarked_score (d r : ℝ) (hd : 0 < d) (hr : 0 < r)
    (Q : Word → ℝ) (hQ : ∀ y, 0 < Q y) (h0 : Q [] = 1) (K : ℝ) (hK : 0 < K)
    (hprod : ∀ y z, Q (y ++ z) ≤ K * Q y * Q z)
    (xs : List Pair) (h : ∀ p ∈ xs, p.2.Sublist p.1) :
    (xs.map (logScore d r Q)).sum - xs.length * Real.log K ≤
      Real.log (row d r (inputs xs) (outputs xs)) - Real.log (Q (outputs xs)) := by
  induction xs with
  | nil => simp [inputs, outputs, row, expect, h0]
  | cons p xs ih =>
    have hp := h p (by simp)
    have ht (q : Pair) (hq : q ∈ xs) := h q (by simp [hq])
    have ih' := ih ht
    let x := inputs xs
    let y := outputs xs
    have rp := (row_pos_iff_sublist d r hd hr p.1 p.2).mpr hp
    have rt := (row_pos_iff_sublist d r hd hr x y).mpr (genuine_sublist _ ht)
    have hr' := Real.log_le_log (mul_pos rp rt) (product_le_row_append d r hd.le hr.le p.1 x p.2 y)
    rw [Real.log_mul rp.ne' rt.ne'] at hr'
    have hq' := Real.log_le_log (hQ _) (hprod p.2 y)
    rw [Real.log_mul (mul_pos hK (hQ _)).ne' (hQ _).ne', Real.log_mul hK.ne' (hQ _).ne'] at hq'
    change _ ≤ Real.log (row d r (p.1 ++ x) (p.2 ++ y)) - Real.log (Q (p.2 ++ y))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, logScore]
    change _ ≤ Real.log (row d r x y) - Real.log (Q y) at ih'
    linarith

/-- A sum of reliable short scores makes the true trace pass the single
unmarked likelihood test, even when some short-block traces are empty. -/
theorem true_test_of_scores (d r : ℝ) (hd : 0 < d) (hr : 0 < r)
    (Q : Word → ℝ) (hQ : ∀ y, 0 < Q y) (h0 : Q [] = 1) (K : ℝ) (hK : 0 < K)
    (hprod : ∀ y z, Q (y ++ z) ≤ K*Q y*Q z) (α : ℝ)
    (xs : List Pair) (h : ∀ p ∈ xs, p.2.Sublist p.1)
    (hhigh : (xs.length:ℝ)*(Real.log K + α) ≤ (xs.map (logScore d r Q)).sum) :
    Passes d r α Q xs.length (inputs xs) (outputs xs) := by
  have hh := unmarked_score d r hd hr Q hQ h0 K hK hprod xs h
  have hp := (row_pos_iff_sublist d r hd hr _ _).mpr (genuine_sublist xs h)
  apply (le_div_iff₀ (hQ _)).mp
  apply (Real.le_log_iff_exp_le (div_pos hp (hQ _))).mp
  rw [Real.log_div hp.ne' (hQ _).ne']
  linarith

/-- Chernoff factorization under a separated product upper bound. The law ν
of m chunks may have arbitrary dependence, dominated by C^m times the product
of their common marginal μ. The chunk scores may be negative. -/
theorem separated_chernoff {X : Type*} [Fintype X] (m : Nat)
    (μ : X → ℝ) (ν : (Fin m → X) → ℝ) (score : X → ℝ) (C lam a M : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hC : 0 ≤ C) (hlam : 0 ≤ lam)
    (hdom : ∀ z, ν z ≤ C^m * ∏ j, μ (z j))
    (hmoment : ∑ x, μ x * Real.exp (-lam * score x) ≤ M) :
    ∑ z : Fin m → X, (if (∑ j, score (z j)) ≤ m*a then ν z else 0) ≤
      (C * M * Real.exp (lam*a))^m := by
  classical
  have good (z : Fin m → X) :
      (if (∑ j, score (z j)) ≤ m*a then ν z else 0) ≤
      (C * Real.exp (lam*a))^m * ∏ j, (μ (z j) * Real.exp (-lam*score (z j))) := by
    have pos := Finset.prod_nonneg (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => hμ (z j))
    by_cases hz : (∑ j, score (z j)) ≤ m*a
    · simp only [hz, ↓reduceIte]
      apply (hdom z).trans
      rw [mul_pow, Finset.prod_mul_distrib]
      have hsum : (∑ j, -lam*score (z j)) = -lam * ∑ j, score (z j) := by rw [Finset.mul_sum]
      rw [← Real.exp_sum, hsum, ← Real.exp_nat_mul]
      have one : 1 ≤ Real.exp (m*(lam*a)) * Real.exp (-lam * ∑ j, score (z j)) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        nlinarith [mul_le_mul_of_nonneg_left hz hlam]
      nlinarith [mul_le_mul_of_nonneg_left one (mul_nonneg (pow_nonneg hC m) pos)]
    · simp only [hz, ↓reduceIte]
      exact mul_nonneg (pow_nonneg (mul_nonneg hC (Real.exp_pos _).le) _) (Finset.prod_nonneg
        fun j _ => mul_nonneg (hμ _) (Real.exp_pos _).le)
  calc
    _ ≤ _ := Finset.sum_le_sum (fun z _ => good z)
    _ = (C * Real.exp (lam*a))^m * (∑ x, μ x * Real.exp (-lam*score x))^m := by
      rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin m) x => μ x * Real.exp (-lam*score x))]
      simp
    _ ≤ (C * Real.exp (lam*a))^m * M^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun x _ =>
        mul_nonneg (hμ x) (Real.exp_pos _).le) hmoment m)
        (pow_nonneg (mul_nonneg hC (Real.exp_pos _).le) m)
    _ = _ := by ring


/-- Distribution of the sum of statistics of independent deletion traces.
This recursion samples each true short trace from its actual unmarked row. -/
noncomputable def sumLaw (d r : ℝ) (Z : Word → Word → ℝ) :
    List Word → (ℝ → ℝ) → ℝ
  | [], f => f 0
  | x :: xs, f => expect d r x (fun y => sumLaw d r Z xs (fun s => f (Z x y + s)))

private theorem sumLaw_mono {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (Z : Word → Word → ℝ)
    (xs : List Word) (f g : ℝ → ℝ) (h : ∀ s, f s ≤ g s) : sumLaw d r Z xs f ≤ sumLaw d r Z xs g := by
  induction xs generalizing f g with
  | nil => exact h 0
  | cons x xs ih => exact expect_mono d r hd hr _ _ _ (fun y => ih _ _ (fun s => h (Z x y+s)))

private theorem sumLaw_mul (d r : ℝ) (Z : Word → Word → ℝ) (xs : List Word) (f : ℝ → ℝ) (a : ℝ) :
    sumLaw d r Z xs (fun s => f s * a) = sumLaw d r Z xs f * a := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumLaw, ih, expect_mul_right]

private theorem mono_on_sublist {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (x : Word)
    (f g : Word → ℝ) (h : ∀ y, y.Sublist x → f y ≤ g y) : expect d r x f ≤ expect d r x g := by
  rw [expect_congr_sublist d r x f (fun y => min (f y) (g y)) (fun y hy => (min_eq_left (h y hy)).symm)]
  exact expect_mono d r hd hr x _ _ (fun y => min_le_right _ _)

/-- Finite exponential-moment upper bound, using the second-order remainder
of exp on [-1,1]. It is needed only on genuine row outputs. -/
private theorem short_mgf {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (h1 : d+r=1)
    (x : Word) (Z : Word → ℝ) {a L lam : ℝ}
    (hmean : expect d r x Z = -a) (hn : ∀ y, y.Sublist x → |Z y| ≤ L)
    (hl : 0 ≤ lam) (hsmall : lam * L ≤ 1) :
    expect d r x (fun y => Real.exp (lam*Z y)) ≤ 1 - lam*a + (lam*L)^2 := by
  let bound := fun y => 1 + Z y * lam + (lam*L)^2
  have cmp (y : Word) (hy : y.Sublist x) : Real.exp (lam*Z y) ≤ bound y := by
    have hab : |lam*Z y| ≤ lam*L := by
      rw [abs_mul, abs_of_nonneg hl]; exact mul_le_mul_of_nonneg_left (hn y hy) hl
    have hrem := Real.abs_exp_sub_one_sub_id_le (hab.trans hsmall)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs] at hsq
    have hle := le_trans (le_abs_self _) hrem
    dsimp [bound]; linarith
  apply (mono_on_sublist hd hr x _ bound cmp).trans_eq
  simp only [bound, expect_add, expect_mul_right, expect_const _ _ h1, hmean]
  ring

private theorem product_mgf {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r)
    (Z : Word → Word → ℝ) (xs : List Word) (lam M : ℝ) (hM : 0 ≤ M)
    (h : ∀ x ∈ xs, expect d r x (fun y => Real.exp (lam * Z x y)) ≤ M) :
    sumLaw d r Z xs (fun s => Real.exp (lam*s)) ≤ M^xs.length := by
  induction xs with
  | nil => simp [sumLaw]
  | cons x xs ih =>
    have hrest := ih (fun z hz => h z (by simp [hz]))
    have hfirst := h x (by simp)
    have factor (y : Word) :
        sumLaw d r Z xs (fun s => Real.exp (lam*(Z x y+s))) =
        sumLaw d r Z xs (fun s => Real.exp (lam*s)) * Real.exp (lam * Z x y) := by
      simp only [mul_add, Real.exp_add, mul_comm (Real.exp (lam * Z x y)) _, sumLaw_mul]
    simp only [sumLaw, factor, List.length_cons, pow_succ]
    calc
      _ ≤ expect d r x (fun y => Real.exp (lam * Z x y) * M^xs.length) :=
        expect_mono _ _ hd hr _ _ _ (fun y => by
          rw [mul_comm (Real.exp _) _]
          exact mul_le_mul_of_nonneg_right hrest (Real.exp_pos _).le)
      _ = expect d r x (fun y => Real.exp (lam * Z x y)) * M^xs.length := expect_mul_right ..
      _ ≤ _ := by
        rw [mul_comm (M^xs.length) M]; exact mul_le_mul_of_nonneg_right hfirst (pow_nonneg hM _)

/-- Conditional on any fixed raw probe, bounded short scores deviate below
their own row means by a positive slack with an exponential tail in the number
of blocks. Set Z(x,y) = rowMean(x) − score(x,y) − a. The constants depend only
on the common bound L and the slack a, uniformly over all lists of raw words. -/
theorem conditional_mask_concentration {d r a L : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r)
    (h1 : d+r=1) (ha : 0 < a) (hL : 0 < L) :
    ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧ ∀ (Z : Word → Word → ℝ) (xs : List Word),
      (∀ x ∈ xs, expect d r x (Z x) = -a) →
      (∀ x ∈ xs, ∀ y, y.Sublist x → |Z x y| ≤ L) →
      sumLaw d r Z xs (fun s => if 0 ≤ s then 1 else 0) ≤ M^xs.length := by
  let lam := min (min (1/L) (a/(2*L^2))) (1/a)
  have hlam : 0 < lam := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hlL : lam*L ≤ 1 := (le_div_iff₀ hL).mp ((min_le_left ..).trans (min_le_left ..) : lam ≤ 1/L)
  have hl2 : lam*(2*L^2) ≤ a := (le_div_iff₀ (by positivity : 0<2*L^2)).mp
    ((min_le_left ..).trans (min_le_right ..) : lam ≤ a/(2*L^2))
  have hla : lam*a ≤ 1 := (le_div_iff₀ ha).mp (min_le_right .. : lam ≤ 1/a)
  let M := 1-lam*a + (lam*L)^2
  have hM : 0 ≤ M := by dsimp [M]; nlinarith [sq_nonneg (lam*L)]
  have hM1 : M < 1 := by
    dsimp [M]
    nlinarith [mul_le_mul_of_nonneg_left hl2 hlam.le, mul_pos hlam ha]
  refine ⟨M,hM,hM1,?_⟩
  intro Z xs hmean hbound
  apply (sumLaw_mono hd hr Z xs _ (fun s => Real.exp (lam*s)) ?_).trans
  · exact product_mgf hd hr Z xs lam M hM (fun x hx =>
      short_mgf hd hr h1 x _ (hmean x hx) (hbound x hx) hlam.le hlL)
  · intro s
    split
    · exact Real.one_le_exp_iff.mpr (mul_nonneg hlam.le (by assumption))
    · exact (Real.exp_pos _).le


private def words : Nat → Finset Word
  | 0 => {[]}
  | n+1 => insert [] (((words n).image (false :: ·)) ∪ ((words n).image (true :: ·)))

private theorem in_words {x : Word} {n : Nat} (h : x.length ≤ n) : x ∈ words n := by
  induction n generalizing x with
  | zero =>
    have : x = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, words]
  | succ n ih =>
    cases x with
    | nil => simp [words]
    | cons b x =>
      have hx := ih (x := x) (by simpa using h)
      cases b <;> simp [words, hx]

noncomputable def predictor (d r : ℝ) (Q : Word → ℝ) (x : Word) : ℝ :=
  expect d r x (fun y => logScore d r Q (x,y))

noncomputable def centered (d r : ℝ) (Q : Word → ℝ) (a : ℝ) (x y : Word) : ℝ :=
  predictor d r Q x - logScore d r Q (x,y) - a

private theorem expected_centered {d r : ℝ} (h1 : d+r=1) (Q : Word → ℝ) (a : ℝ) (x : Word) :
    expect d r x (centered d r Q a x) = -a := by
  have he (y : Word) : centered d r Q a x y = (predictor d r Q x + logScore d r Q (x,y)*(-1)) + (-a) := by
    unfold centered; ring
  rw [show centered d r Q a x = fun y => (predictor d r Q x + logScore d r Q (x,y)*(-1)) + (-a) from funext he]
  simp only [expect_add, expect_const _ _ h1, expect_mul_right, predictor]
  ring

/-- m independent, fixed-length genuine short traces, sampled within the raw
deletion experiment; L is obtained from the finite set of supported pairs. -/
theorem mask_score_concentration {d r a : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (h1 : d+r=1)
    (Q : Word → ℝ) (A : Nat) (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧ ∀ xs : List Word, (∀ x ∈ xs, x.length ≤ A) →
      sumLaw d r (centered d r Q a) xs (fun s => if 0 ≤ s then 1 else 0) ≤ M^xs.length := by
  let Z := centered d r Q a
  let L : ℝ := 1 + ∑ x ∈ words A, ∑ y ∈ words A, |Z x y|
  have hL : 0 < L := by
    have := Finset.sum_nonneg (s := words A) (fun x _ => Finset.sum_nonneg
      (s := words A) (fun y _ => abs_nonneg (Z x y)))
    dsimp [L]; linarith
  obtain ⟨M,hn,hu,hm⟩ := conditional_mask_concentration hd hr h1 ha hL
  refine ⟨M,hn,hu,fun xs hs => hm Z xs (fun x _ => expected_centered h1 Q a x) ?_⟩
  intro x hx y hy
  have one := Finset.single_le_sum (f := fun z => |Z x z|) (fun z (_ : z ∈ words A) => abs_nonneg _)
    (in_words (hy.length_le.trans (hs x hx)))
  have two := Finset.single_le_sum (f := fun z => ∑ y ∈ words A, |Z z y|)
    (fun z (_ : z ∈ words A) => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (in_words (hs x hx))
  dsimp only [L]; linarith

/-- The hidden true short traces are used only to prove a bound for the single
observable channel row after concatenation. -/
noncomputable def blockLaw (d r : ℝ) : List Word → (List Pair → ℝ) → ℝ
  | [], f => f []
  | x :: xs, f => expect d r x (fun y => blockLaw d r xs (fun ps => f ((x,y)::ps)))

private theorem concat_blockLaw (d r : ℝ) (xs : List Word) (f : Word → ℝ) :
    blockLaw d r xs (fun ps => f (outputs ps)) = expect d r xs.flatten f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatten_cons, expect_append]
    change expect d r x (fun y => blockLaw d r xs (fun ps => f (y ++ outputs ps))) = _
    apply congrArg (expect d r x)
    funext y
    exact ih (fun z => f (y ++ z))

private theorem sum_blockLaw (d r : ℝ) (xs : List Word) (Z : Word → Word → ℝ) (f : ℝ → ℝ) :
    blockLaw d r xs (fun ps => f ((ps.map (fun p => Z p.1 p.2)).sum)) = sumLaw d r Z xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [blockLaw, sumLaw, List.map_cons, List.sum_cons]
    apply congrArg (expect d r x)
    funext y
    exact ih (fun v => f (Z x y + v))

private theorem actual_block_mono {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (xs : List Word)
    (f g : List Pair → ℝ) (h : ∀ ps, ps.map Prod.fst = xs → (∀ p ∈ ps, p.2.Sublist p.1) → f ps ≤ g ps) :
    blockLaw d r xs f ≤ blockLaw d r xs g := by
  induction xs generalizing f g with
  | nil => exact h [] rfl (by simp)
  | cons x xs ih =>
    apply mono_on_sublist hd hr x
    intro y hy
    apply ih
    intro ps hxs hs
    exact h ((x,y)::ps) (by simp [hxs]) (by
      intro p hp
      cases List.mem_cons.mp hp with
      | inl he => simpa [he] using hy
      | inr ht => exact hs p ht)

private theorem centered_sum (d r : ℝ) (Q : Word → ℝ) (a : ℝ) (ps : List Pair) :
    (ps.map (fun p => centered d r Q a p.1 p.2)).sum =
    ((ps.map Prod.fst).map (predictor d r Q)).sum - (ps.map (logScore d r Q)).sum - ps.length*a := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    unfold centered; ring

/-- TIT V.1, the conditional deletion-mask step. On any fixed raw probe whose
row predictors average at least log K + α + a, the *ordinary concatenated row*
fails the threshold test with probability at most M^m. The uniform M<1 depends
on A, d, r, Q and a, independent of the raw probe and its number of blocks. -/
theorem genuine_probe_reliability {d r a : ℝ} (hd : 0 < d) (hr : 0 < r) (h1 : d+r=1)
    (Q : Word → ℝ) (hQ : ∀ y, 0 < Q y) (h0 : Q [] = 1) (K : ℝ) (hK : 0 < K)
    (hprod : ∀ y z, Q (y ++ z) ≤ K*Q y*Q z) (A : Nat) (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧ ∀ (α : ℝ) (xs : List Word), (∀ x ∈ xs, x.length ≤ A) →
      (xs.length:ℝ)*(Real.log K + α + a) ≤ (xs.map (predictor d r Q)).sum →
      expect d r xs.flatten (fun y => @ite ℝ (Passes d r α Q xs.length xs.flatten y)
        (Classical.propDecidable _) 0 1) ≤ M^xs.length := by
  classical
  obtain ⟨M,hl,hu,hm⟩ := mask_score_concentration hd.le hr.le h1 Q A ha
  refine ⟨M,hl,hu,?_⟩
  intro α xs hlen hscore
  rw [← concat_blockLaw]
  apply le_trans _ (hm xs hlen)
  rw [← sum_blockLaw]
  apply actual_block_mono hd.le hr.le
  intro ps he h
  have hl : ps.length = xs.length := by simpa using congrArg List.length he
  have hx : inputs ps = xs.flatten := by rw [inputs,he]
  by_cases hp : Passes d r α Q xs.length xs.flatten (outputs ps)
  · simp [hp]; split <;> norm_num
  · have small : (ps.map (logScore d r Q)).sum < (ps.length:ℝ)*(Real.log K + α) := by
      by_contra! hbig
      exact hp (by simpa only [hl,hx] using true_test_of_scores d r hd hr Q hQ h0 K hK hprod α ps h hbig)
    rw [centered_sum, he, hl]
    rw [hl] at small
    have : 0 ≤ (xs.map (predictor d r Q)).sum - (ps.map (logScore d r Q)).sum - xs.length*a := by linarith
    simp [hp,this]

end BDC.Probe
