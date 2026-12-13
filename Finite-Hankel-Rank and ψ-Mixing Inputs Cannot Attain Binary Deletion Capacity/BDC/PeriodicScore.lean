import BDC.PeriodicRow
import BDC.BinomialEntropy
import BDC.BlockLimit
import Mathlib.Analysis.Convex.Jensen

/-! Row scores along a periodic orbit. Cross-entropies here are expressed in
nats; conversion to the paper's bits divides by `Real.log 2`. -/
namespace BDC.PeriodicScore
open BDC.Channel BDC.PeriodicRow BDC.Information BDC.AntiConcentration
open scoped BigOperators
noncomputable section

/-- Almost-additivity with uniformly bounded defect produces a slope with the
same uniform error, by comparing common multiples of two block lengths. -/
theorem slope_of_defect (F : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (defect : ∀ n m, |F (n+m)-F n-F m| ≤ B) :
    ∃ a : ℝ, ∀ n, |F n - n*a| ≤ B := by
  have rep (k n : ℕ) : |F ((k+1)*n) - (k+1:ℝ)*F n| ≤ k*B := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := abs_add_le (F ((k+1)*n+n)-F ((k+1)*n)-F n) (F ((k+1)*n)-(k+1:ℝ)*F n)
      have hd := defect ((k+1)*n) n
      simp only [Nat.succ_mul, Nat.cast_succ] at *
      have lhs : F (k*n+n+n) - ((k:ℝ)+1+1)*F n =
          (F (k*n+n+n)-F (k*n+n)-F n) + (F (k*n+n)-((k:ℝ)+1)*F n) := by ring
      rw [lhs, show ((k:ℝ)+1)*B = B + k*B by ring]
      exact h.trans (add_le_add hd ih)
  let L : Set ℝ := Set.range (fun n : ℕ => (F (n+1)-B)/(n+1:ℝ))
  have cross (n m : ℕ) : (F (n+1)-B)/(n+1:ℝ) ≤ (F (m+1)+B)/(m+1:ℝ) := by
    have h₁ := (abs_le.mp (rep m (n+1))).1
    have h₂ := (abs_le.mp (rep n (m+1))).2
    rw [Nat.mul_comm] at h₁
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have lb : L.Nonempty := Set.range_nonempty _
  have ub : BddAbove L := by
    refine ⟨(F (0+1)+B)/(0+1:ℝ), ?_⟩
    intro t ht
    obtain ⟨n,hn⟩ := ht
    rw [← hn]
    simpa only [Nat.cast_zero] using cross n 0
  refine ⟨sSup L, fun n => ?_⟩
  cases n with
  | zero =>
    have h := defect 0 0
    simpa using h
  | succ n =>
    have lo := le_csSup ub (Set.mem_range_self n)
    have hi : sSup L ≤ (F (n+1)+B)/(n+1:ℝ) := by
      apply csSup_le lb
      intro t ht
      obtain ⟨m,hm⟩ := ht
      rw [← hm]
      exact cross m n
    change (F (n+1)-B)/(n+1:ℝ) ≤ sSup L at lo
    rw [div_le_iff₀ (by positivity)] at lo
    rw [le_div_iff₀ (by positivity)] at hi
    push_cast
    apply abs_le.mpr
    constructor <;> nlinarith

def crossEntropy (d : ℝ) (Q : Word → ℝ) (x : Word) :=
  expect d (1-d) x (fun y => -Real.log (Q y))

private theorem expect_on {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (x : Word)
    (f g : Word → ℝ) (h : ∀ y, y.Sublist x → f y ≤ g y) :
    expect d r x f ≤ expect d r x g := by
  induction x generalizing f g with
  | nil => exact h [] (.slnil)
  | cons b x ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih f g (fun y hy => h y (hy.cons b))) hd)
      (mul_le_mul_of_nonneg_left (ih _ _ (fun y hy => h (b::y) (hy.cons_cons b))) hr)

private theorem add_const (d r : ℝ) (h : d+r=1) (x : Word) (f : Word → ℝ) (c : ℝ) :
    expect d r x (fun y => f y+c) = expect d r x f+c := by
  rw [expect_add, expect_const _ _ h]

theorem raw_append (V : Orbit) (s n m : ℕ) :
    raw V s (n+m) = raw V s n ++ raw V (s+n) m := by
  induction n generalizing s with
  | zero => simp [raw]
  | succ n ih =>
    simp only [Nat.succ_add, raw, List.cons_append,ih]
    rfl

theorem raw_phase (V : Orbit) (s m n : ℕ) :
    raw V (s+m*V.h) n = raw V s n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,PeriodicRow.raw_periodic,ih]

private theorem cross_append_upper {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (x z : Word)
    (Q : Word → ℝ) (C : ℝ)
    (h : ∀ u, u.Sublist x → ∀ v, v.Sublist z →
      -Real.log (Q (u++v)) ≤ -Real.log (Q u) + (-Real.log (Q v)) + C) :
    crossEntropy d Q (x++z) ≤ crossEntropy d Q x + crossEntropy d Q z + C := by
  have hn : d+(1-d)=1 := by ring
  unfold crossEntropy
  rw [expect_append]
  calc
    _ ≤ expect d (1-d) x (fun u => -Real.log (Q u) +
        (expect d (1-d) z (fun v => -Real.log (Q v))+C)) := by
      apply expect_on hd (sub_nonneg.mpr hd1)
      intro u hu
      have hh := expect_on hd (sub_nonneg.mpr hd1) z _ _ (h u hu)
      simp only [add_const d (1-d) hn, expect_add, expect_const d (1-d) hn] at hh
      linarith
    _ = _ := by rw [add_const d (1-d) hn]; ring

private theorem cross_append_lower {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (x z : Word)
    (Q : Word → ℝ) (C : ℝ)
    (h : ∀ u, u.Sublist x → ∀ v, v.Sublist z →
      -Real.log (Q u) + (-Real.log (Q v)) - C ≤ -Real.log (Q (u++v))) :
    crossEntropy d Q x + crossEntropy d Q z - C ≤ crossEntropy d Q (x++z) := by
  have hn : d+(1-d)=1 := by ring
  unfold crossEntropy
  rw [expect_append]
  calc
    _ = expect d (1-d) x (fun u => -Real.log (Q u) +
        (expect d (1-d) z (fun v => -Real.log (Q v))-C)) := by rw [add_const d (1-d) hn];ring
    _ ≤ _ := by
      apply expect_on hd (sub_nonneg.mpr hd1)
      intro u hu
      have hh := expect_on hd (sub_nonneg.mpr hd1) z _ _ (h u hu)
      have hsub (a b : ℝ) : a+b-C = (a+b)+(-C) := by ring
      simp only [hsub, add_const d (1-d) hn, expect_add, expect_const d (1-d) hn] at hh
      linarith

/-- Linear cross-entropy, up to a constant independent of block length, against
any quasi-multiplicative reference positive on this periodic orbit's row support. -/
theorem periodic_crossEntropy_linear (V : Orbit) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (Q : Word → ℝ) {l u : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hpos : ∀ j y, y.Sublist (raw V 0 (j*V.h)) → 0 < Q y)
    (prod : ∀ a b, l*Q a*Q b ≤ Q (a++b) ∧ Q (a++b) ≤ u*Q a*Q b) :
    ∃ t : ℝ, ∀ j : ℕ, |crossEntropy d Q (raw V 0 (j*V.h))-j*t| ≤ |Real.log l|+|Real.log u| := by
  apply slope_of_defect _ (by positivity)
  intro n m
  rw [Nat.add_mul,raw_append]
  simp only [Nat.zero_add]
  rw [show raw V (n*V.h) (m*V.h) = raw V 0 (m*V.h) by simpa using raw_phase V 0 n (m*V.h)]
  have upper := cross_append_upper hd hd1 (raw V 0 (n*V.h)) (raw V 0 (m*V.h)) Q (-Real.log l)
    (fun a ha b hb => by
      have h₁ := hpos n a ha
      have h₂ := hpos m b hb
      have h := Real.log_le_log (mul_pos (mul_pos hl h₁) h₂) (prod a b).1
      rw [Real.log_mul (mul_pos hl h₁).ne' h₂.ne',Real.log_mul hl.ne' h₁.ne'] at h
      linarith)
  have lower := cross_append_lower hd hd1 (raw V 0 (n*V.h)) (raw V 0 (m*V.h)) Q (Real.log u)
    (fun a ha b hb => by
      have h₁ := hpos n a ha
      have h₂ := hpos m b hb
      have h := Real.log_le_log ((mul_pos (mul_pos hl h₁) h₂).trans_le (prod a b).1) (prod a b).2
      rw [Real.log_mul (mul_pos hu h₁).ne' h₂.ne',Real.log_mul hu.ne' h₁.ne'] at h
      linarith)
  apply abs_le.mpr
  constructor
  · linarith [le_abs_self (Real.log u), abs_nonneg (Real.log l)]
  · linarith [neg_le_abs (Real.log l),abs_nonneg (Real.log u)]

/-- A direct lower bound on E log(K+1) for the actual survivor count, using
the exact mean reciprocal bound (so rare lower-tail events cause no loss). -/
theorem mean_log_count {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (hdr : d+r=1) (n : ℕ) :
    Real.log (r*(n+1:ℝ)) ≤ countExpect d r n (fun k => Real.log (k+1:ℝ)) := by
  let c := r*(n+1:ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have term (k : ℕ) : Real.log c - Real.log (k+1:ℝ) ≤ c*(k+1:ℝ)⁻¹-1 := by
    have hu : 0 < (k+1:ℝ) := by positivity
    have hh := Real.log_le_sub_one_of_pos (div_pos hc hu)
    rw [Real.log_div hc.ne' hu.ne'] at hh
    simpa only [div_eq_mul_inv] using hh
  have hh := Finset.sum_le_sum (s := Finset.range (n+1))
    (fun k _ => mul_le_mul_of_nonneg_left (term k) (atom_nonneg d r hd hr.le n k))
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,sum_atom d r hdr,mul_one,one_mul,
    sum_bin_test] at hh
  have he : countExpect d r n (fun k => c*(k+1:ℝ)⁻¹) =
      c * countExpect d r n (fun k => (k+1:ℝ)⁻¹) := by
    simpa only [zero_mul,add_zero] using countExpect_linear d r c 0 n
      (fun k => (k+1:ℝ)⁻¹) (fun _ => 0)
  rw [he] at hh
  have up : c * countExpect d r n (fun k => (k+1:ℝ)⁻¹) ≤ 1 := mean_reciprocal hd hr hdr n
  linarith

private theorem ref_pos (V : Orbit) {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (n : ℕ) (y : Word) (hy : y.Sublist (raw V 0 n)) : 0 < orbitTrace V d y := by
  have hw := (row_pos_iff_sublist d (1-d) hd (sub_pos.mpr hd1) _ _).mpr hy
  have h := periodic_row_bound V hd hd1 0 n V.hpos y
  have hq : 0 < 1-d^V.h := sub_pos.mpr (pow_lt_one₀ hd.le hd1 V.hpos.ne')
  by_contra! hno
  have hnon : 0 ≤ (V.h:ℝ)*(1-d^V.h) / ((1-d)*Real.sqrt (min (d^V.h) (1-d^V.h))) := by positivity
  have hu := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hnon hno)
    (Real.sqrt_nonneg (y.length+1))
  linarith

def penalty (V : Orbit) (d : ℝ) (n : ℕ) :=
  expect d (1-d) (raw V 0 n) (fun y =>
    Real.log (row d (1-d) (raw V 0 n) y) - Real.log (orbitTrace V d y))

private theorem log_length (d : ℝ) (x : Word) :
    expect d (1-d) x (fun y => Real.log (y.length+1 : ℝ)) =
    countExpect d (1-d) x.length (fun k => Real.log (k+1:ℝ)) :=
  expect_length d (1-d) x (fun k => Real.log (k+1:ℝ))

private theorem exp_linear (d r a b : ℝ) (x : Word) (f g : Word → ℝ) :
    expect d r x (fun y => a*f y + b*g y) = a*expect d r x f+b*expect d r x g := by
  rw [expect_add]
  simpa only [mul_comm] using congrArg₂ (·+·) (expect_mul_right d r x f a)
    (expect_mul_right d r x g b)

theorem penalty_upper (V : Orbit) {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ∃ B : ℝ, ∀ n : ℕ, penalty V d n ≤ B - (1/2)*Real.log (n+1:ℝ) := by
  let c := (V.h:ℝ)*(1-d^V.h)/((1-d)*Real.sqrt (min (d^V.h) (1-d^V.h)))
  have ht := V.hpos
  have hq : 0 < 1-d^V.h := sub_pos.mpr (pow_lt_one₀ hd.le hd1 V.hpos.ne')
  have hc : 0 < c := by unfold c; positivity
  refine ⟨Real.log c - (1/2)*Real.log (1-d), fun n => ?_⟩
  let x := raw V 0 n
  have hn : d+(1-d)=1 := by ring
  have hlen : x.length=n := PeriodicRow.raw_len ..
  have hrow (y : Word) (hy : y.Sublist x) : Real.log (row d (1-d) x y) - Real.log (orbitTrace V d y)
      ≤ (Real.log c)*1 + (-(1/2))*Real.log (y.length+1:ℝ) := by
    have hw := (row_pos_iff_sublist d (1-d) hd (sub_pos.mpr hd1) x y).mpr hy
    have hp := ref_pos V hd hd1 n y hy
    have he := Real.log_le_log hw (periodic_row_bound V hd hd1 0 n V.hpos y)
    change _ ≤ Real.log (c * orbitTrace V d y / Real.sqrt (y.length+1)) at he
    rw [Real.log_div (mul_pos hc hp).ne' (by positivity),Real.log_mul hc.ne' hp.ne',
      Real.log_sqrt (by positivity)] at he
    linarith
  have he := expect_on hd.le (sub_nonneg.mpr hd1.le) x _ _ hrow
  rw [exp_linear _ _ _ _ _ (fun _ => 1) (fun y => Real.log (y.length+1:ℝ)),
    expect_const _ _ hn, log_length, hlen] at he
  have hlow := mean_log_count hd.le (sub_pos.mpr hd1) hn n
  rw [Real.log_mul (sub_pos.mpr hd1).ne' (by positivity)] at hlow
  change _ ≤ _ at he
  unfold penalty
  change expect d (1-d) x _ ≤ _
  linarith

/-- Exact KL comparison with a normalized binomial-length cylinder reference;
zero-mass periodic cylinders are included. -/
theorem penalty_lower (V : Orbit) {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (n : ℕ) :
    countExpect d (1-d) n (fun k => Real.log (binMass d (1-d) n k)) ≤ penalty V d n := by
  let x := raw V 0 n
  let w := row d (1-d) x
  let b := binMass d (1-d) n
  let q := fun y : Word => b y.length * orbitTrace V d y
  have hx : x.length = n := PeriodicRow.raw_len ..
  have hn : d+(1-d)=1 := by ring
  have nonneg (y : Word) : 0 ≤ w y := row_nonneg _ _ hd.le (sub_nonneg.mpr hd1.le) _ _
  have qnonneg (y : Word) : 0 ≤ q y := mul_nonneg (atom_nonneg d (1-d) hd.le (sub_nonneg.mpr hd1.le) n _) (by
    unfold orbitTrace; exact div_nonneg (Finset.sum_nonneg fun s _ => fixed_nonneg V hd.le hd1 s y) (by positivity))
  have posb (y : Word) (hy : y.Sublist x) : 0 < b y.length := by
    have hlen : y.length ≤ n := hx ▸ hy.length_le
    rw [show b y.length = row d (1-d) (List.replicate n false) (List.replicate y.length false) from
      (row_replicate _ _ _ _ _).symm]
    exact (row_pos_iff_sublist d (1-d) hd (sub_pos.mpr hd1) _ _).mpr
      (List.replicate_sublist_replicate false |>.mpr hlen)
  have hq (y : Word) (hw : 0 < w y) : 0 < q y := by
    have hy := (row_pos_iff_sublist d (1-d) hd (sub_pos.mpr hd1) x y).mp hw
    exact mul_pos (posb y hy) (ref_pos V hd hd1 n y hy)
  have h := Subadditivity.log_sum (fun y : Subadditivity.Out n => w (Subadditivity.word n y))
    (fun y => q (Subadditivity.word n y)) (fun y => nonneg _) (fun y => qnonneg _) (fun y => hq _)
  have qtot : sumWords n q = 1 := reference_normalized _ _ hn n _ (orbit_empty V hd.le hd1)
    (orbit_consistent V hd.le hd1)
  have wtot : sumWords n w = 1 := hx ▸ row_normalized d (1-d) hn x
  rw [Subadditivity.sum_out,Subadditivity.sum_out,qtot,wtot] at h
  simp only [Subadditivity.term,Real.log_one,sub_self,mul_zero,Subadditivity.divNat] at h
  rw [Subadditivity.sum_out n (fun y => w y * (Real.log (w y) - Real.log (q y))), ←hx,sum_row_mul] at h
  have eq := expect_congr_sublist d (1-d) x
    (fun y => Real.log (w y)-Real.log (q y))
    (fun y => 1*(Real.log (w y)-Real.log (orbitTrace V d y)) + (-1)*Real.log (b y.length))
    (fun y hy => by rw [show q y = b y.length * orbitTrace V d y from rfl,
      Real.log_mul (posb _ hy).ne' (ref_pos V hd hd1 n _ hy).ne'];ring)
  rw [eq,exp_linear, expect_length d (1-d) x (fun k => Real.log (b k)),hx] at h
  change countExpect d (1-d) n (fun k => Real.log (b k)) ≤ expect d (1-d) x
    (fun y => Real.log (w y)-Real.log (orbitTrace V d y))
  linarith

private theorem score_split (V : Orbit) (d : ℝ) (Q : Word → ℝ) (n : ℕ) :
    rowScore d (1-d) Q (raw V 0 n) * Real.log 2 = crossEntropy d Q (raw V 0 n) -
      crossEntropy d (orbitTrace V d) (raw V 0 n) + penalty V d n := by
  let x := raw V 0 n
  let P := orbitTrace V d
  let w := row d (1-d) x
  have hn : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  change (expect d (1-d) x (fun y => bits (w y) - bits (Q y))) * Real.log 2 = _
  rw [← expect_mul_right]
  have term (y : Word) : (bits (w y)-bits (Q y))*Real.log 2 =
      (1 * (-Real.log (Q y)) + (-1)*(-Real.log (P y))) + (Real.log (w y)-Real.log (P y)) := by
    unfold bits
    field_simp
    ring
  simp only [term, expect_add]
  rw [show (expect d (1-d) x (fun y => 1 * -Real.log (Q y))) =
      crossEntropy d Q x by simp only [one_mul];rfl]
  have neg := expect_mul_right d (1-d) x (fun y => -Real.log (P y)) (-1)
  have he : expect d (1-d) x (fun y => -1 * -Real.log (P y)) = -crossEntropy d P x := by
    simpa only [mul_comm,mul_neg_one,neg_one_mul,crossEntropy] using neg
  rw [he]
  change _+(-_)+_ = _- _+_
  rfl

/-- TIT (10), in bits. The bounded remainder is uniform in the number of
periods, including j=0. Using log₂(m+1) extends the formula to m=0 and differs
from log₂ m by a bounded amount for m≥1. -/
theorem periodic_score_asymptotic (V : Orbit) {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (Q : Word → ℝ) {l u : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hpos : ∀ j y, y.Sublist (raw V 0 (j*V.h)) → 0 < Q y)
    (prod : ∀ a b, l*Q a*Q b ≤ Q (a++b) ∧ Q (a++b) ≤ u*Q a*Q b) :
    ∃ a K : ℝ, 0 ≤ K ∧ ∀ j : ℕ,
      |rowScore d (1-d) Q (raw V 0 (j*V.h)) -
        ((j*V.h : ℝ)*a - bits ((j*V.h : ℝ)+1)/2)| ≤ K := by
  let A := |Real.log l| + |Real.log u|
  let L := (1-d)*d^V.h
  let U := (V.h:ℝ)
  let D := |Real.log L| + |Real.log U|
  have hL : 0 < L := by dsimp [L]; positivity
  have hu' := V.hpos
  have hU : 0 < U := by unfold U; exact_mod_cast V.hpos
  obtain ⟨t,ht⟩ := periodic_crossEntropy_linear V hd.le hd1.le Q hl hu hpos prod
  obtain ⟨v,hv⟩ := periodic_crossEntropy_linear V hd.le hd1.le (orbitTrace V d) hL hU
    (fun j y hy => ref_pos V hd hd1 _ _ hy) (orbit_product V hd hd1)
  obtain ⟨B,hB⟩ := penalty_upper V hd hd1
  let C := A+D+|B|+Real.log 4+1
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨(t-v)/(U*Real.log 2), C/Real.log 2, by dsimp [C,A,D];positivity, ?_⟩
  intro j
  let m := j*V.h
  have hm : (m:ℝ) = j*U := by dsimp [m,U]; push_cast; rfl
  have a1 := abs_le.mp (ht j)
  have a2 := abs_le.mp (hv j)
  have pu := hB m
  have pl := penalty_lower V hd hd1 m
  have ent := BinomialEntropy.entropy_upper hd.le (sub_nonneg.mpr hd1.le) (by ring) m
  have spl := score_split V d Q m
  change -A ≤ crossEntropy d Q (raw V 0 m) - j*t ∧ _ ≤ A at a1
  change -D ≤ crossEntropy d (orbitTrace V d) (raw V 0 m) - j*v ∧ _ ≤ D at a2
  have bound : |rowScore d (1-d) Q (raw V 0 m)*Real.log 2 -
      ((j:ℝ)*(t-v) - Real.log ((m:ℝ)+1)/2)| ≤ C := by
    unfold C
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self B,abs_nonneg B]
  apply (le_div_iff₀ l2).mpr
  rw [←abs_of_pos l2,←abs_mul]
  have eq : (rowScore d (1-d) Q (raw V 0 m) - (((j:ℝ)*U)*((t-v)/(U*Real.log 2)) -
      bits ((j:ℝ)*U+1)/2)) * Real.log 2 =
      rowScore d (1-d) Q (raw V 0 m)*Real.log 2 -
      ((j:ℝ)*(t-v) - Real.log ((m:ℝ)+1)/2) := by
    rw [hm]
    unfold bits
    field_simp [l2.ne',hU.ne']
  simp only [abs_of_pos l2]
  change |(rowScore d (1-d) Q (raw V 0 m) - (((j:ℝ)*U)*((t-v)/(U*Real.log 2)) -
      bits ((j:ℝ)*U+1)/2)) * Real.log 2| ≤ C
  rw [eq]
  exact bound

end
end BDC.PeriodicScore
