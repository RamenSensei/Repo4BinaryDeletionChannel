import BDC.AntiConcentration

/-! TIT (9). Work on the retained subsequence of a periodic raw sequence.
A geometric waiting time is counted by the deleted sites before its survivor.
A fictitious survivor just after the raw window adds one independent factor
`r`, converting the trailing deletions into an ordinary geometric gap. -/
namespace BDC.PeriodicRow
open BDC.Channel BDC.AntiConcentration
open scoped BigOperators
noncomputable section

/-- Fixed starting phase in a periodic raw sequence of positive period h. -/
structure Orbit where
  h : ℕ
  hpos : 0 < h
  bit : ℕ → Bool
  periodic : ∀ s, bit (s+h) = bit s

def raw (V : Orbit) (s : ℕ) : ℕ → Word
  | 0 => []
  | n+1 => V.bit s :: raw V (s+1) n

theorem raw_periodic (V : Orbit) (n s : ℕ) :
    raw V (s+V.h) n = raw V s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [raw, V.periodic]
    rw [show s+V.h+1 = s+1+V.h by omega, ih]

/-- Row extended by zero to negative window lengths. -/
private def prob (V : Orbit) (d : ℝ) (s : ℕ) (n : ℤ) (y : Word) :=
  if n < 0 then 0 else row d (1-d) (raw V s n.toNat) y

private theorem first (V : Orbit) (d : ℝ) (s : ℕ) (n : ℤ) (b : Bool) (y : Word) :
    prob V d s n (b::y) = d*prob V d (s+1) (n-1) (b::y) +
      (if V.bit s = b then (1-d)*prob V d (s+1) (n-1) y else 0) := by
  by_cases hn : n ≤ 0
  · have hneg : n-1 < 0 := by omega
    by_cases h : n < 0
    · simp [prob,h,hneg]
    · have h0 : n=0 := by omega
      simp [h0,prob,raw,row,expect]
  · have eq : n.toNat = (n-1).toNat+1 := by omega
    simp only [prob, if_neg (by omega : ¬n<0), if_neg (by omega : ¬n-1<0), eq, raw, row, expect,
      List.cons.injEq]
    by_cases hb : V.bit s = b <;> simp [hb, expect_zero]

private theorem raw_split (V : Orbit) (d : ℝ) (t s : ℕ) (n : ℤ) (b : Bool) (y : Word) :
    prob V d s n (b::y) = d^t * prob V d (s+t) (n-t) (b::y) +
      ∑ a ∈ Finset.range t, if V.bit (s+a) = b then
        (1-d)*d^a * prob V d (s+a+1) (n-(a:ℤ)-1) y else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ih, first V d (s+t) (n-t) b y, Finset.sum_range_succ]
    simp only [Nat.cast_succ, Nat.add_succ, pow_succ]
    rw [show n - ((t:ℤ)+1) = n - t - 1 by omega]
    by_cases hb : V.bit (s+t) = b <;> simp only [hb, ↓reduceIte] <;> ring

/-- Sparse count law on the lattice of raw period lengths. -/
private def coeff (q : ℝ) (h k : ℕ) (i : ℤ) :=
  if 0 ≤ i ∧ (h : ℤ) ∣ i then negBin q k (i.toNat/h) else 0

private theorem coeff_succ (q : ℝ) {h : ℕ} (hh : 0 < h) (k : ℕ) (i : ℤ) :
    coeff q h (k+1) i = q*coeff q h (k+1) (i-h) + (1-q)*coeff q h k i := by
  by_cases hi : 0 ≤ i
  · by_cases hv : (h:ℤ) ∣ i
    · obtain ⟨z,hz⟩ := hv
      have hz0 : 0 ≤ z := nonneg_of_mul_nonneg_right (hz ▸ hi) (by exact_mod_cast hh)
      lift z to ℕ using hz0
      subst i
      cases z with
      | zero =>
        simp [coeff, Nat.ne_of_gt hh, negBin, bin_formula,pow_succ]
        exact Or.inl (mul_comm _ _)
      | succ z =>
        have hsub : (h:ℤ) * (z+1:ℕ) - h = h*z := by push_cast; ring
        rw [hsub]
        have red (a : ℕ) (l : ℕ) : coeff q h l ((h:ℤ)*a) = negBin q l a := by
          rw [coeff, if_pos (show 0 ≤ (h:ℤ)*a ∧ (h:ℤ) ∣ (h:ℤ)*a from ⟨by positivity, dvd_mul_right ..⟩)]
          simp only [← Int.natCast_mul, Int.toNat_natCast, Nat.mul_div_cancel_left _ hh]
        rw [red,red,red]
        simp only [negBin]
        rw [show (k+1)+(z+1) = (k+1+z)+1 by omega, binMass_succ_succ,
          show k+(z+1) = k+1+z by omega]
        ring
    · have hs : ¬ (h:ℤ) ∣ i-h := by intro hw; exact hv ((dvd_sub_left (dvd_refl _)).mp hw)
      simp [coeff, hv, hs]
  · have hi' : ¬ 0 ≤ i-h := by omega
    simp only [coeff, hi, hi', false_and, ↓reduceIte, mul_zero, add_zero]

/-- Average over the residues of the gaps before each survivor and one final
gap after the last survivor. The function f tests their total raw cost. -/
private def residueTest (V : Orbit) (d : ℝ) (s : ℕ) : Word → (ℕ → ℝ) → ℝ
  | [], f => ∑ a ∈ Finset.range V.h, residueWeight d V.h a * f a
  | b::y, f => ∑ a ∈ Finset.range V.h, if V.bit (s+a) = b then
      residueWeight d V.h a * residueTest V d (s+a+1) y (fun t => f (a+1+t)) else 0

/-- Retained cylinder law of a fixed raw phase, sampled by independent geometric
jumps; a complete period of extra raw skips preserves all letters. -/
def fixedTrace (V : Orbit) (d : ℝ) (s : ℕ) (y : Word) :=
  residueTest V d s y (fun _ => 1)

/-- The retained law of the uniform raw-phase periodic orbit. -/
def orbitTrace (V : Orbit) (d : ℝ) (y : Word) :=
  (∑ s ∈ Finset.range V.h, fixedTrace V d s y) / V.h

private theorem residue_linear (V : Orbit) (d : ℝ) (s : ℕ) (y : Word) (A B : ℝ)
    (f g : ℕ → ℝ) :
    residueTest V d s y (fun t => A*f t+B*g t) =
      A*residueTest V d s y f + B*residueTest V d s y g := by
  induction y generalizing s f g with
  | nil =>
    simp only [residueTest, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  | cons b y ih =>
    simp only [residueTest, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : V.bit (s+i)=b <;> simp only [h, ↓reduceIte, mul_zero, add_zero]
    rw [ih _ (fun t => f (i+1+t)) (fun t => g (i+1+t))]
    ring

private theorem residue_zero (V : Orbit) (d : ℝ) (s : ℕ) (y : Word) :
    residueTest V d s y (fun _ => 0) = 0 := by
  simpa only [zero_mul,add_zero] using
    residue_linear V d s y 0 0 (fun _ => 1) (fun _ => 1)

private def model (V : Orbit) (d : ℝ) (s : ℕ) (n : ℤ) (y : Word) (k : ℕ) :=
  residueTest V d s y (fun t => coeff (d^V.h) V.h k (n-t))

private theorem model_neg (V : Orbit) (d : ℝ) (s : ℕ) {n : ℤ} (hn : n < 0) (y : Word) (k : ℕ) :
    model V d s n y k = 0 := by
  unfold model
  have he (t : ℕ) : coeff (d^V.h) V.h k (n-t) = 0 := by
    simp only [coeff, if_neg (by omega : ¬(0 ≤ n-t ∧ (V.h:ℤ) ∣ n-t))]
  simp only [he,residue_zero]

private theorem model_step (V : Orbit) (d : ℝ) (s : ℕ) (n : ℤ) (y : Word) (k : ℕ) :
    model V d s n y (k+1) =
      d^V.h * model V d s (n-V.h) y (k+1) + (1-d^V.h)*model V d s n y k := by
  unfold model
  rw [← residue_linear]
  congr 1
  funext t
  rw [coeff_succ _ V.hpos]
  rw [show n-t-(V.h:ℤ) = n-V.h-t by omega]

private theorem model_cons (V : Orbit) (d : ℝ) (s : ℕ) (n : ℤ) (b : Bool) (y : Word) (k : ℕ) :
    model V d s n (b::y) k =
      ∑ a ∈ Finset.range V.h, if V.bit (s+a) = b then residueWeight d V.h a *
        model V d (s+a+1) (n-a-1) y k else 0 := by
  simp only [model,residueTest]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hb : V.bit (s+a)=b <;> simp only [hb,↓reduceIte]
  congr 2
  funext t
  congr 1
  push_cast
  ring

private theorem empty_row (d : ℝ) (x : Word) : row d (1-d) x [] = d^x.length := by
  induction x with
  | nil => simp [row, expect]
  | cons b x ih =>
    simpa [row, expect, expect_zero, mul_comm, pow_succ] using congrArg (d * ·) ih

theorem raw_len (V : Orbit) (s n : ℕ) : (raw V s n).length = n := by
  induction n generalizing s <;> simp [raw, *]

private theorem empty_model (V : Orbit) {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1)
    (s : ℕ) (n : ℕ) :
    model V d s n [] 0 = (1-d)*prob V d s n [] := by
  simp only [model, residueTest, prob, Int.natCast_nonneg, not_lt.mpr, ↓reduceIte,
    Int.toNat_natCast, empty_row, raw_len]
  let a := n%V.h
  let j := n/V.h
  have ha : a < V.h := Nat.mod_lt _ V.hpos
  have decomp : V.h*j+a = n := by simpa [a,j,add_comm] using Nat.mod_add_div n V.h
  rw [Finset.sum_eq_single a]
  · have eq : (n:ℤ) - a = (V.h:ℤ)*j := by
      have hn : (V.h:ℤ)*j+a=n := by exact_mod_cast decomp
      omega
    rw [eq]
    have hpos : 0 ≤ (V.h:ℤ)*j := by positivity
    rw [coeff,if_pos (show 0 ≤ (V.h:ℤ)*j ∧ (V.h:ℤ) ∣ (V.h:ℤ)*j from ⟨hpos,dvd_mul_right ..⟩)]
    simp only [← Int.natCast_mul,Int.toNat_natCast,Nat.mul_div_cancel_left _ V.hpos]
    rw [← geometric_residue_factor hd hd1 V.hpos, decomp]
  · intro b hb he
    have hh : ¬(V.h:ℤ) ∣ (n:ℤ)-b := by
      intro h
      have hm : b % V.h = n % V.h := Nat.modEq_iff_dvd.mpr h
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] at hm
      exact he hm
    simp only [coeff, hh, and_false, ↓reduceIte, mul_zero]
  · exact fun hn => False.elim (hn (Finset.mem_range.mpr ha))

private theorem model_exact (V : Orbit) {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1)
    (s : ℕ) (n : ℤ) (y : Word) :
    model V d s n y y.length = (1-d)*prob V d s n y := by
  induction y generalizing s n with
  | nil =>
    by_cases hn : n < 0
    · simp [model_neg V d s hn, prob, hn]
    lift n to ℕ using le_of_not_gt hn
    exact empty_model V hd hd1 s n
  | cons b y ih =>
    by_cases hn : n < 0
    · simp [model_neg V d s hn, prob, hn]
    lift n to ℕ using le_of_not_gt hn
    clear hn
    induction n using Nat.strong_induction_on generalizing s with
    | h n prev =>
      rw [List.length_cons, model_step, model_cons V d s (n:ℤ) b y y.length]
      have hp : prob V d (s+V.h) (n-V.h) (b::y) = prob V d s (n-V.h) (b::y) := by
        simp only [prob,raw_periodic]
      have outer : model V d s ((n:ℤ)-V.h) (b::y) (y.length+1) =
          (1-d)*prob V d s (n-V.h) (b::y) := by
        by_cases small : n < V.h
        · have hs : (n:ℤ)-V.h < 0 := by omega
          simp [model_neg V d s hs, prob, hs]
        · have hs : (n:ℤ)-V.h = ((n-V.h : ℕ):ℤ) := by omega
          rw [hs]
          exact prev (n-V.h) (by have := V.hpos; omega) s
      rw [outer,raw_split V d V.h s (n:ℤ) b y,hp,mul_add,Finset.mul_sum,Finset.mul_sum]
      congr 1
      · ring
      apply Finset.sum_congr rfl
      intro a _
      by_cases hb : V.bit (s+a)=b <;> simp only [hb,↓reduceIte,mul_zero]
      rw [ih]
      unfold residueWeight
      have hq : d^V.h < 1 := pow_lt_one₀ hd hd1 (Nat.ne_of_gt V.hpos)
      field_simp [(sub_pos.mpr hq).ne']

private theorem residue_mono (V : Orbit) {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1)
    (s : ℕ) (y : Word) (f g : ℕ → ℝ) (h : ∀ t, f t ≤ g t) :
    residueTest V d s y f ≤ residueTest V d s y g := by
  have hw (a : ℕ) : 0 ≤ residueWeight d V.h a := by
    unfold residueWeight
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hd1.le) (pow_nonneg hd a))
      (sub_nonneg.mpr (pow_le_one₀ hd hd1.le))
  induction y generalizing s f g with
  | nil => exact Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h _) (hw a))
  | cons b y ih =>
    apply Finset.sum_le_sum
    intro a _
    by_cases hb : V.bit (s+a)=b <;> simp only [hb,↓reduceIte,le_refl]
    exact mul_le_mul_of_nonneg_left (ih _ _ _ (fun t => h _)) (hw a)

private theorem test_constant (V : Orbit) (d : ℝ) (s : ℕ) (y : Word) (c : ℝ) :
    residueTest V d s y (fun _ => c) = c*fixedTrace V d s y := by
  simpa only [fixedTrace, mul_one,zero_mul,add_zero] using
    residue_linear V d s y c 0 (fun _ => 1) (fun _ => 1)

theorem fixed_empty (V : Orbit) {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1) (s : ℕ) :
    fixedTrace V d s [] = 1 := by
  simpa only [fixedTrace,residueTest,mul_one] using residue_sum hd hd1 V.hpos

theorem fixed_nonneg (V : Orbit) {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1) (s : ℕ) (y : Word) :
    0 ≤ fixedTrace V d s y := by
  simpa only [fixedTrace,residue_zero] using residue_mono V hd hd1 s y
    (fun _ => 0) (fun _ => 1) (fun _ => zero_le_one)

/-- The periodic row anti-concentration bound, uniform over the raw window
length, phase and unmarked word. The displayed constant depends only on the
retention probability and the period. -/
theorem periodic_row_bound (V : Orbit) {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (s n : ℕ) (hs : s < V.h) (y : Word) :
    row d (1-d) (raw V s n) y ≤
      ((V.h : ℝ)*(1-d^V.h) / ((1-d)*Real.sqrt (min (d^V.h) (1-d^V.h)))) *
      orbitTrace V d y / Real.sqrt (y.length+1 : ℝ) := by
  let q := d^V.h
  have hq : 0 < q := pow_pos hd _
  have hq1 : q < 1 := pow_lt_one₀ hd.le hd1 (Nat.ne_of_gt V.hpos)
  let c := (1-q)/(Real.sqrt (min q (1-q)) * Real.sqrt (y.length+1 : ℝ))
  have point (t : ℕ) : coeff q V.h y.length ((n:ℤ)-t) ≤ c := by
    unfold coeff
    split
    · exact negBin_atom_le hq hq1 _ _
    · dsimp [c]; positivity
  have hb := residue_mono V hd.le hd1 s y _ _ point
  rw [test_constant] at hb
  change model V d s n y y.length ≤ _ at hb
  rw [model_exact V hd.le hd1] at hb
  simp only [prob,if_neg (not_lt.mpr <| Int.natCast_nonneg n),Int.toNat_natCast] at hb
  have hphase : fixedTrace V d s y ≤ ∑ t ∈ Finset.range V.h, fixedTrace V d t y :=
    Finset.single_le_sum (fun t _ => fixed_nonneg V hd.le hd1 t y) (Finset.mem_range.mpr hs)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hh : (V.h : ℝ) ≠ 0 := by exact_mod_cast V.hpos.ne'
  have scaled := hb.trans (mul_le_mul_of_nonneg_left hphase hc)
  calc
    _ ≤ c * (∑ t ∈ Finset.range V.h, fixedTrace V d t y) / (1-d) := by
      exact (le_div_iff₀ (sub_pos.mpr hd1)).mpr (by simpa only [mul_comm] using scaled)
    _ = _ := by
      unfold orbitTrace c q
      field_simp

theorem fixed_cons (V : Orbit) (d : ℝ) (s : ℕ) (b : Bool) (y : Word) :
    fixedTrace V d s (b::y) = ∑ a ∈ Finset.range V.h, if V.bit (s+a)=b then
      residueWeight d V.h a * fixedTrace V d (s+a+1) y else 0 := rfl

theorem fixed_periodic (V : Orbit) (d : ℝ) (s : ℕ) (y : Word) :
    fixedTrace V d (s+V.h) y = fixedTrace V d s y := by
  induction y generalizing s with
  | nil => rfl
  | cons b y ih =>
    rw [fixed_cons, fixed_cons]
    apply Finset.sum_congr rfl
    intro a _
    rw [show s+V.h+a = s+a+V.h by omega, V.periodic, show s+a+V.h+1 = s+a+1+V.h by omega, ih]

theorem fixed_consistent (V : Orbit) {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1)
    (s : ℕ) (y : Word) :
    fixedTrace V d s (y++[false]) + fixedTrace V d s (y++[true]) = fixedTrace V d s y := by
  induction y generalizing s with
  | nil =>
    simp only [List.nil_append, fixed_cons, fixed_empty V hd hd1, mul_one, ← Finset.sum_add_distrib]
    rw [← residue_sum hd hd1 V.hpos]
    apply Finset.sum_congr rfl
    intro a _
    cases V.bit (s+a) <;> simp
  | cons b y ih =>
    simp only [List.cons_append, fixed_cons, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : V.bit (s+a)=b <;> simp only [h,↓reduceIte, ←mul_add, ih, add_zero]

private theorem shifted_sum (h : ℕ) (f : ℕ → ℝ) (per : ∀ s, f (s+h)=f s) (a : ℕ) :
    ∑ s ∈ Finset.range h, f (s+a) = ∑ s ∈ Finset.range h, f s := by
  induction a with
  | zero => simp
  | succ a ih =>
    have t := Finset.sum_range_succ' (fun s => f (s+a)) h
    rw [Finset.sum_range_succ, ih, show h+a = a+h by omega, per] at t
    simp only [Nat.succ_add, Nat.add_succ, Nat.zero_add] at t ⊢
    linarith

theorem orbit_empty (V : Orbit) {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1) : orbitTrace V d [] = 1 := by
  have hh : (V.h : ℝ) ≠ 0 := by exact_mod_cast V.hpos.ne'
  simp [orbitTrace, fixed_empty V hd hd1, hh]

theorem orbit_consistent (V : Orbit) {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1) (y : Word) :
    orbitTrace V d (y++[false]) + orbitTrace V d (y++[true]) = orbitTrace V d y := by
  simp only [orbitTrace, ← add_div, ← Finset.sum_add_distrib, fixed_consistent V hd hd1]

theorem orbit_stationary (V : Orbit) {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1) (y : Word) :
    orbitTrace V d (false::y) + orbitTrace V d (true::y) = orbitTrace V d y := by
  unfold orbitTrace
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  simp only [fixed_cons, ← Finset.sum_add_distrib]
  have sum (s a : ℕ) :
      (if V.bit (s+a) = false then residueWeight d V.h a * fixedTrace V d (s+a+1) y else 0) +
      (if V.bit (s+a) = true then residueWeight d V.h a * fixedTrace V d (s+a+1) y else 0) =
      residueWeight d V.h a * fixedTrace V d (s+(a+1)) y := by
    cases V.bit (s+a) <;> simp [Nat.add_assoc]
  simp only [sum]
  rw [Finset.sum_comm]
  have shift (a : ℕ) := shifted_sum V.h (fun s => fixedTrace V d s y)
    (fun s => fixed_periodic V d s y) (a+1)
  simp only [← Finset.mul_sum, shift, ← Finset.sum_mul, residue_sum hd hd1 V.hpos,one_mul]

private def phaseValue (V : Orbit) (d : ℝ) (b : Bool) (y : Word) (s : ℕ) :=
  if V.bit s = b then fixedTrace V d (s+1) y else 0

private theorem fixed_cons_phase (V : Orbit) (d : ℝ) (s : ℕ) (b : Bool) (y : Word) :
    fixedTrace V d s (b::y) =
      ∑ a ∈ Finset.range V.h, residueWeight d V.h a * phaseValue V d b y (s+a) := by
  rw [fixed_cons]
  apply Finset.sum_congr rfl
  intro a _
  unfold phaseValue
  split <;> simp

private theorem orbit_cons_phase (V : Orbit) {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1)
    (b : Bool) (y : Word) :
    orbitTrace V d (b::y) =
      (∑ a ∈ Finset.range V.h, phaseValue V d b y a)/V.h := by
  unfold orbitTrace
  simp only [fixed_cons_phase]
  rw [Finset.sum_comm]
  have per (a : ℕ) : phaseValue V d b y (a+V.h) = phaseValue V d b y a := by
    simp only [phaseValue, V.periodic, show a+V.h+1 = a+1+V.h by omega, fixed_periodic]
  simp only [← Finset.mul_sum, shifted_sum V.h _ per, ←Finset.sum_mul, residue_sum hd hd1 V.hpos,one_mul]

private theorem phase_bounds (V : Orbit) {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (s : ℕ) (y : Word) :
    ((1-d)*d^V.h) * orbitTrace V d y ≤ fixedTrace V d s y ∧
    fixedTrace V d s y ≤ V.h * orbitTrace V d y := by
  have hh : (1:ℝ) ≤ V.h := by exact_mod_cast V.hpos
  have hcoef : (1-d)*d^V.h ≤ 1 := mul_le_one₀ (by linarith) (pow_nonneg hd.le _) (pow_le_one₀ hd.le hd1.le)
  cases y with
  | nil => simp only [orbit_empty V hd.le hd1, fixed_empty V hd.le hd1, mul_one]; exact ⟨hcoef,hh⟩
  | cons b y =>
    let Z := phaseValue V d b y
    have zpos (t : ℕ) : 0 ≤ Z t := by unfold Z phaseValue; split <;> simp [fixed_nonneg V hd.le hd1]
    have per (a : ℕ) : Z (a+V.h) = Z a := by
      simp only [Z,phaseValue, V.periodic, show a+V.h+1=a+1+V.h by omega, fixed_periodic]
    have sum := shifted_sum V.h Z per s
    have sum' : ∑ a ∈ Finset.range V.h, Z (s+a) = ∑ a ∈ Finset.range V.h, Z a := by simpa [add_comm] using sum
    have rhopos (a : ℕ) : 0 ≤ residueWeight d V.h a := by
      unfold residueWeight
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hd1.le) (pow_nonneg hd.le _))
        (sub_nonneg.mpr (pow_le_one₀ hd.le hd1.le))
    have den : 0 < 1-d^V.h := sub_pos.mpr (pow_lt_one₀ hd.le hd1 V.hpos.ne')
    have low (a : ℕ) (ha : a ∈ Finset.range V.h) : (1-d)*d^V.h ≤ residueWeight d V.h a := by
      unfold residueWeight
      rw [le_div_iff₀ den]
      calc
        _ ≤ ((1-d)*d^V.h)*1 := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hd.le V.h]) (by positivity)
        _ ≤ _ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le hd1.le (Finset.mem_range.mp ha).le)
            (sub_nonneg.mpr hd1.le)
    have high (a : ℕ) (ha : a ∈ Finset.range V.h) : residueWeight d V.h a ≤ 1 := by
      rw [← residue_sum hd.le hd1 V.hpos]
      exact Finset.single_le_sum (fun t _ => rhopos t) ha
    rw [fixed_cons_phase, orbit_cons_phase V hd.le hd1]
    change _ * ((∑ a ∈ Finset.range V.h, Z a)/V.h) ≤
      (∑ a ∈ Finset.range V.h, residueWeight d V.h a * Z (s+a)) ∧ _ ≤ _
    have hs : 0 ≤ ∑ a ∈ Finset.range V.h, Z a := Finset.sum_nonneg fun a _ => zpos a
    have hdv : (∑ a ∈ Finset.range V.h, Z a)/V.h ≤ ∑ a ∈ Finset.range V.h, Z a :=
      div_le_self hs hh
    constructor
    · calc
        _ ≤ ((1-d)*d^V.h)*(∑ a ∈ Finset.range V.h, Z a) :=
          mul_le_mul_of_nonneg_left hdv (by positivity)
        _ = _ := by rw [←sum',Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_right (low a ha) (zpos _))
    · have hhh : (V.h:ℝ) ≠ 0 := by linarith
      rw [mul_div_cancel₀ _ hhh]
      rw [←sum']
      apply Finset.sum_le_sum
      intro a ha
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (high a ha) (zpos (s+a))

private theorem fixed_product (V : Orbit) {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (s : ℕ) (u v : Word) :
    fixedTrace V d s u * (((1-d)*d^V.h) * orbitTrace V d v) ≤ fixedTrace V d s (u++v) ∧
    fixedTrace V d s (u++v) ≤ fixedTrace V d s u * (V.h * orbitTrace V d v) := by
  induction u generalizing s with
  | nil => simpa only [fixed_empty V hd.le hd1,List.nil_append, one_mul] using phase_bounds V hd hd1 s v
  | cons b u ih =>
    simp only [List.cons_append, fixed_cons, Finset.sum_mul]
    have hw (i : ℕ) : 0 ≤ residueWeight d V.h i := by
      unfold residueWeight
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hd1.le) (pow_nonneg hd.le _))
        (sub_nonneg.mpr (pow_le_one₀ hd.le hd1.le))
    constructor <;> apply Finset.sum_le_sum <;> intro i hi <;>
      by_cases hb : V.bit (s+i)=b <;> simp only [hb,↓reduceIte,mul_assoc,zero_mul,le_refl]
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (ih (s+i+1)).1 (hw i)
    · exact mul_le_mul_of_nonneg_left (ih (s+i+1)).2 (hw _)

/-- Both sides of the retained product comparison for the periodic reference,
including cylinders of zero mass. -/
theorem orbit_product (V : Orbit) {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (u v : Word) :
    ((1-d)*d^V.h) * orbitTrace V d u * orbitTrace V d v ≤ orbitTrace V d (u++v) ∧
    orbitTrace V d (u++v) ≤ V.h * orbitTrace V d u * orbitTrace V d v := by
  have hh : 0 < (V.h:ℝ) := by exact_mod_cast V.hpos
  have lo := Finset.sum_le_sum (s := Finset.range V.h) (fun s _ => (fixed_product V hd hd1 s u v).1)
  have hi := Finset.sum_le_sum (s := Finset.range V.h) (fun s _ => (fixed_product V hd hd1 s u v).2)
  simp only [← Finset.sum_mul] at lo hi
  change _ * ((∑ s ∈ Finset.range V.h, fixedTrace V d s u)/V.h) * orbitTrace V d v ≤
      (∑ s ∈ Finset.range V.h, fixedTrace V d s (u++v))/V.h ∧
      (∑ s ∈ Finset.range V.h, fixedTrace V d s (u++v))/V.h ≤
      V.h * ((∑ s ∈ Finset.range V.h, fixedTrace V d s u)/V.h) * orbitTrace V d v
  constructor
  · rw [le_div_iff₀ hh]
    convert lo using 1
    field_simp
  · rw [div_le_iff₀ hh]
    convert hi using 1
    field_simp

end
end BDC.PeriodicRow
