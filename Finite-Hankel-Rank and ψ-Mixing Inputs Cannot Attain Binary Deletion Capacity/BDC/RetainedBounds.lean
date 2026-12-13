import BDC.Thinning

namespace BDC.Thinning
open BDC.Cylinders BDC.Source
open scoped ENNReal
noncomputable section

def skip (k : ℕ) (F : Word → E) (w : Word) : E := exactSum k (fun z => F (z++w))

theorem skip_comp (g k : ℕ) (F : Word → E) (w : Word) :
    skip k (skip g F) w = skip (g+k) F w := by
  simp only [skip, exactSum_append g k, List.append_assoc]
  have swap (i j : ℕ) (f : Word → Word → E) :
      exactSum i (fun s => exactSum j (fun t => f s t)) =
      exactSum j (fun t => exactSum i (fun s => f s t)) := by
    induction i generalizing f with
    | zero => rfl
    | succ i ih => simp only [exactSum, ih, exactSum_add]
  exact swap k g (fun z t => F (t++(z++w)))

theorem skip_comp_fun (g k : ℕ) (F : Word → E) : skip k (skip g F) = skip (g+k) F :=
  funext (skip_comp g k F)


theorem skip_one (F : Word → E) (w : Word) : skip 1 F w = F (false::w)+F (true::w) := rfl

theorem read_head (d : E) (a : Bool) (y : Word) (F : Word → E) :
    read d (a::y) F =
      (1-d) * read d y (fun t => F (a::t)) + d * read d (a::y) (skip 1 F) := by
  let f := fun k : ℕ => (1-d)*d^k*exactSum k (fun z => read d y (fun t => F (z++a::t)))
  change (∑' k, f k) = _
  calc (∑' k, f k) = f 0 + ∑' k, f (k+1) := tsum_eq_zero_add' ENNReal.summable
       _ = _ := by
        simp only [f, pow_zero, mul_one, exactSum, List.nil_append, read, ← ENNReal.tsum_mul_left]
        congr 1
        apply tsum_congr
        intro k
        simp only [skip_one, read_add, exactSum_add, pow_succ, List.cons_append]
        ring

theorem skip_consistent (F : Word → E)
    (h : ∀ u, F (u++[false])+F (u++[true])=F u) :
    ∀ u, skip 1 F (u++[false])+skip 1 F (u++[true])=skip 1 F u := by
  intro u
  simp only [skip_one]
  rw [add_add_add_comm]
  exact congrArg₂ (·+·) (h (false::u)) (h (true::u))

/-- If every possible deferred suffix is dominated by B after g raw sites,
then the original fragment is dominated by B. The argument sums over an
unknown mask in the first g sites and never conditions on observed letters. -/
theorem bound_after_gap (d : E) (hd : d ≤ 1) (g : ℕ) (F : Word → E)
    (hF : ∀ u, F (u++[false])+F (u++[true])=F u) (y : Word) (B : E)
    (hb : ∀ i ≤ g, read d (y.drop i) (skip g F) ≤ B) :
    read d y F ≤ B := by
  induction g generalizing F y with
  | zero =>
    have e : skip 0 F = F := by funext w; simp [skip,exactSum]
    simpa [e] using hb 0 (le_refl 0)
  | succ g ih =>
    cases y with
    | nil =>
      have h := hb 0 (by omega)
      have e : skip (g+1) F [] = F [] := by simpa [skip] using exactSum_right (g+1) F hF []
      simpa only [List.drop_nil,read,e] using h
    | cons a y =>
      rw [read_head]
      have h1 (z : Word) : F (a::z) ≤ skip 1 F z := by
        cases a <;> simp only [skip_one] <;> first | apply self_le_add_right | apply self_le_add_left
      have suf : read d y (skip 1 F) ≤ B := by
        apply ih _ (skip_consistent F hF)
        intro i hi
        rw [skip_comp_fun, Nat.add_comm 1 g]
        simpa using hb (i+1) (by omega)
      have all : read d (a::y) (skip 1 F) ≤ B := by
        apply ih _ (skip_consistent F hF)
        intro i hi
        rw [skip_comp_fun, Nat.add_comm 1 g]
        simpa using hb i (by omega)
      calc
        _ ≤ (1-d)*B + d*B := add_le_add (mul_le_mul_right ((read_mono d y h1).trans suf) _)
          (mul_le_mul_right all _)
        _ = B := by rw [← add_mul, tsub_add_cancel_of_le hd, one_mul]

theorem one_letter (d : E) (hd : d < 1) (F : Word → E)
    (h : ∀ u, F (false::u)+F (true::u) = F u) (b : Bool) : read d [b] F = F [b] := by
  simp only [read, exactSum_left _ F h, ENNReal.tsum_mul_right, geometric_weights d hd, one_mul]

theorem drop_bound (Q : Word → E) (a : E) (ha : a ≤ 1)
    (h : ∀ b y, a*Q y ≤ Q (b::y)) (y : Word) (g i : ℕ) (hi : i ≤ g) :
    a^g * Q (y.drop i) ≤ Q y := by
  have step (i : ℕ) (y : Word) : a^i * Q (y.drop i) ≤ Q y := by
    induction i generalizing y with
    | zero => simp
    | succ i ih =>
      cases y with
      | nil =>
        simpa using mul_le_mul_left (pow_le_one₀ (zero_le) ha (n:=i+1)) (Q [])
      | cons b y =>
        simp only [List.drop_succ_cons, pow_succ', mul_assoc]
        exact (mul_le_mul_right (ih y) a).trans (h b y)
  exact (mul_le_mul_left (pow_le_pow_right_of_le_one' ha hi) _).trans (step i y)

theorem raw_gap_eq (P : Family) (u v : Word) (g : ℕ) :
    ENNReal.ofReal (joint P g u v) = exactSum g (fun z => raw P (u++z++v)) := by
  rw [joint, exactSum_fin]
  exact ENNReal.ofReal_sum_of_nonneg (f := fun z : Fin g → Bool => mass P (u++List.ofFn z++v)) (fun _ _ => (P _).property.1)

/-- Fixed-gap separated comparison implies a pointwise upper bound on every
unmarked outward prefix conditional on an ordinary raw word. The bound also
applies to forbidden raw histories, with zero unnormalized mass on both sides. -/
theorem conditional_prefix_domination {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (P : Family) (hP : Stationary P) (g : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (bounds : ProductBounds P g c C) (letters : ∀ b : Bool, 0 < mass P [b]) :
    ∃ B : E, B ≠ ⊤ ∧ ∀ u y, read (ENNReal.ofReal d) y (fun t => raw P (u++t)) ≤
      B * raw P u * read (ENNReal.ofReal d) y (raw P) := by
  let δ := ENNReal.ofReal d
  let c' := ENNReal.ofReal c
  let C' := ENNReal.ofReal C
  have δ1 : δ < 1 := by simpa [δ] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd0.le).mpr hd1
  let F := raw P
  let Q := fun y => read δ y F
  have cmp (u v : Word) : c' * F u * F v ≤ exactSum g (fun z => F (u++z++v)) ∧
        exactSum g (fun z => F (u++z++v)) ≤ C' * F u * F v := by
    have e := bounds g le_rfl u v
    rw [← raw_gap_eq]
    have hu : 0 ≤ mass P u := (P u).property.1
    constructor
    · simpa only [c',F,raw,ENNReal.ofReal_mul hc.le,ENNReal.ofReal_mul (mul_nonneg hc.le hu)]
        using ENNReal.ofReal_le_ofReal e.1
    · simpa only [C',F,raw,ENNReal.ofReal_mul hC.le,ENNReal.ofReal_mul (mul_nonneg hC.le hu)]
        using ENNReal.ofReal_le_ofReal e.2
  let k := min 1 (δ^g*c') * min (F [false]) (F [true])
  have kp : 0 < k := pos_iff_ne_zero.mpr (mul_ne_zero
    (lt_min zero_lt_one (pos_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hd0).ne')
      (ENNReal.ofReal_pos.mpr hc).ne'))).ne'
    (lt_min (ENNReal.ofReal_pos.mpr (letters false)) (ENNReal.ofReal_pos.mpr (letters true))).ne')
  have F1 : F [] = 1 := by simp [F,raw,hP.1]
  have Fbit (b : Bool) : F [b] ≤ 1 := by
    simpa [F,raw] using ENNReal.ofReal_le_ofReal (show mass P [b] ≤ 1 from (P _).property.2)
  have k1 : k ≤ 1 := (mul_le_mul' (min_le_left ..) ((min_le_left ..).trans (Fbit false))).trans (one_mul 1).le
  have shrink (b : Bool) (y : Word) : k * Q y ≤ Q (b::y) := by
    have hb : min (F [false]) (F [true]) ≤ F [b] := by cases b <;> first | apply min_le_left | apply min_le_right
    have qbit : Q [b] = F [b] := one_letter δ δ1 F (raw_left P hP) b
    cases y with
    | nil =>
      change k * F [] ≤ Q [b]
      rw [F1,mul_one,qbit]
      exact (mul_le_mul' (min_le_left ..) hb).trans (one_mul _).le
    | cons a y =>
      have h := retained_lower δ c' g F (fun u v => (cmp u v).1) [b] a y
      change (δ^g*c')*Q [b]*Q (a::y) ≤ Q (b::a::y) at h
      rw [qbit] at h
      exact (mul_le_mul_left (mul_le_mul' (min_le_right ..) hb) _).trans h
  have kn : k^g ≠ 0 := pow_ne_zero _ kp.ne'
  let B := C'*(k^g)⁻¹
  refine ⟨B, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((ENNReal.inv_ne_top).mpr kn), ?_⟩
  intro u y
  apply bound_after_gap δ δ1.le g
  · intro w
    simpa only [← List.append_assoc] using raw_right P hP (u++w)
  · intro i hi
    have hu : ∀ w, skip g (fun t => raw P (u++t)) w ≤ (C'*F u)*F w := by
      intro w
      simpa only [skip, List.append_assoc] using (cmp u w).2
    have h := read_mono δ (y.drop i) hu
    rw [read_smul] at h
    have drop := drop_bound Q k k1 shrink y g i hi
    have cancel := ENNReal.inv_mul_cancel kn (ne_top_of_le_ne_top ENNReal.one_ne_top (pow_le_one₀ (zero_le) k1))
    have inv : Q (y.drop i) ≤ (k^g)⁻¹ * Q y := by
      simpa only [← mul_assoc, cancel, one_mul] using mul_le_mul_right drop (k^g)⁻¹
    exact h.trans ((mul_le_mul_right inv (C'*F u)).trans_eq (by dsimp only [B,F,Q]; ac_rfl))

/-- Both sides of the retained product inequality in ordinary real probabilities. -/
theorem retained_product {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (P : Family) (hP : Stationary P) (g : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (bounds : ProductBounds P g c C) (letters : ∀ b : Bool, 0 < mass P [b]) :
    ∃ l U : ℝ, 0 < l ∧ 0 < U ∧ ∀ x y,
      l * retained d P x * retained d P y ≤ retained d P (x++y) ∧
      retained d P (x++y) ≤ U * retained d P x * retained d P y := by
  let δ := ENNReal.ofReal d
  let γ := ENNReal.ofReal c
  let F := raw P
  let q := fun y => read δ y F
  have hd : δ < 1 := by simpa [δ] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd0.le).mpr hd1
  have fin (y : Word) : q y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (read_le_empty δ hd F (raw_right P hP) y)
  have lower (u v : Word) : γ*F u*F v ≤ exactSum g (fun z => F (u++z++v)) := by
    rw [← raw_gap_eq]
    have hu : 0 ≤ mass P u := (P _).property.1
    simpa only [γ,F,raw,ENNReal.ofReal_mul hc.le,ENNReal.ofReal_mul (mul_nonneg hc.le hu)]
      using ENNReal.ofReal_le_ofReal (bounds g le_rfl u v).1
  obtain ⟨B,hB,h⟩ := conditional_prefix_domination hd0 hd1 P hP g hc hC bounds letters
  refine ⟨min 1 (d^g*c), max 1 B.toReal, lt_min zero_lt_one (mul_pos (pow_pos hd0 _) hc),
    lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro x y
  have ub : q (x++y) ≤ (B*q y) * q x := by
    change read δ (x++y) F ≤ _
    rw [read_append, ← read_smul]
    exact read_mono δ x (fun u => (h u y).trans_eq (by dsimp only [q,F]; ac_rfl))
  have toU := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hB (fin y)) (fin x)) ub
  have uq : retained d P (x++y) ≤ B.toReal * retained d P x * retained d P y := by
    simpa only [ENNReal.toReal_mul,retained,q,F,δ,mul_right_comm B.toReal] using toU
  have nonneg (w : Word) : 0 ≤ retained d P w := ENNReal.toReal_nonneg
  constructor
  · cases y with
    | nil =>
      have q0 : retained d P [] = 1 := by simp [retained,read,raw,hP.1]
      simp only [q0,mul_one,List.append_nil]
      simpa using mul_le_mul_of_nonneg_right (min_le_left 1 (d^g*c)) (nonneg x)
    | cons a y =>
      have e := ENNReal.toReal_mono (fin (x++a::y)) (retained_lower δ γ g F lower x a y)
      have e' : d^g*c*retained d P x*retained d P (a::y) ≤ retained d P (x++a::y) := by
        simpa only [δ,γ,retained,F,ENNReal.toReal_mul,ENNReal.toReal_pow,
          ENNReal.toReal_ofReal hd0.le, ENNReal.toReal_ofReal hc.le] using e
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right ..)
        (nonneg x)) (nonneg _)).trans e'
  · exact uq.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (nonneg x)) (nonneg y))

end
end BDC.Thinning
