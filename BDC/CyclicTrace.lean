import BDC.CyclicGeometry
import BDC.OffsetLaw

/-! TIT §IV, Lemma 2, for cyclic inputs. Independent geometric waits compare
every phase trace to the stationary average, also when a phase forbids a bit. -/
namespace BDC.CyclicGeometry.System
open BDC.Cylinders BDC.Source BDC.Thinning
open scoped ENNReal BigOperators
noncomputable section

private theorem read_sum {I : Type} (t : Finset I) (δ : E) (y : Word) (f : I → Word → E) :
    read δ y (fun w => ∑ i ∈ t, f i w) = ∑ i ∈ t, read δ y (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_mul] using (read_smul δ y 0 (fun _ => 0))
  | insert i t ht ih => simp only [Finset.sum_insert ht,read_add,ih]

private theorem force_all (δ : E) (hd : δ ≤ 1) (k : ℕ) (F : Word → E)
    (cons : ∀ w, F (w++[false])+F (w++[true])=F w) (y : Word) :
    δ^k * read δ y (skip k F) ≤ read δ y F := by
  cases y with
  | nil =>
    change δ^k * exactSum k (fun z => F (z++[])) ≤ F []
    simp only [List.append_nil]
    have eq := exactSum_right k F cons []
    simp only [List.nil_append] at eq
    rw [eq]
    exact (mul_le_mul_left (pow_le_one₀ (zero_le) hd) _).trans (one_mul _).le
  | cons a y => exact force_gap δ k a y F

variable {P : Family} (S : System P)

theorem read_average (δ : E) (u y : Word) :
    (S.h:E) * read δ y (fun w => raw P (u++w)) = ∑ i, read δ y (fun w => S.F i (u++w)) := by
  rw [← read_smul,← read_sum]
  exact congrArg (read δ y) (funext fun w => S.average_raw (u++w))

/-- The probability of forcing at most 2h skipped bits supplies a uniform lower
comparison between any two initial phases for every retained word. -/
theorem geometric_phase (δ : E) (hd : δ ≤ 1) (i j : Fin S.h) (y : Word) :
    δ^(2*S.h) * read δ y (S.F j) ≤ read δ y (S.F i) := by
  let k := S.h-i.val+j.val
  have cap : k ≤ 2*S.h := by dsimp [k]; have := j.isLt; omega
  have eq : S.advance i k = j := by
    apply Fin.ext
    have e : i.val+k = S.h+j.val := by dsimp [k]; have := i.isLt; omega
    simp [advance,e,Nat.mod_eq_of_lt j.isLt]
  have force := force_all δ hd k (S.F i) (S.right i) y
  rw [S.skip_phase,eq] at force
  exact (mul_le_mul_left (pow_le_pow_right_of_le_one' hd cap) _).trans force

private theorem h_ne (S : System P) : (S.h : E) ≠ 0 := by exact_mod_cast S.positive.ne'

/-- The averaged trace and every fixed-phase trace are uniformly comparable. -/
theorem geometric_stationary (δ : E) (hd : δ ≤ 1) (i : Fin S.h) (y : Word) :
    δ^(2*S.h) * read δ y (raw P) ≤ read δ y (S.F i) ∧
      read δ y (S.F i) ≤ (S.h:E)*read δ y (raw P) := by
  have avg := S.read_average δ [] y
  simp only [List.nil_append] at avg
  constructor
  · apply (ENNReal.mul_le_mul_iff_right (S.h_ne) (ENNReal.natCast_ne_top _)).mp
    rw [mul_left_comm,avg,Finset.mul_sum]
    calc
      _ ≤ ∑ _j : Fin S.h, read δ y (S.F i) := Finset.sum_le_sum (fun j _ => S.geometric_phase δ hd i j y)
      _ = _ := by simp
  · rw [avg]; exact Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ read δ y (S.F j))) (Finset.mem_univ i)

/-- Positive lower comparison at a raw word boundary before reading any future retained symbols. -/
theorem conditional_lower (δ : E) (hd : δ ≤ 1) (i : Fin S.h) (u y : Word) :
    (δ^(S.h+S.G) * ENNReal.ofReal S.c * δ^(2*S.h)) * S.F i u * read δ y (raw P) ≤
      read δ y (fun w => S.F i (u++w)) := by
  obtain ⟨k,hk,cmp⟩ := S.boundary i u
  let A := ENNReal.ofReal S.c * S.F i u
  have h := read_mono δ y (fun w => (cmp w).1)
  rw [read_smul] at h
  have gap := force_all δ hd k (fun w => S.F i (u++w)) (fun w => by simpa only [← List.append_assoc] using S.right i (u++w)) y
  calc
    _ = δ^(S.h+S.G) * (A * (δ^(2*S.h) * read δ y (raw P))) := by dsimp [A]; ac_rfl
    _ ≤ δ^k * (A * read δ y (S.F i)) := mul_le_mul' (pow_le_pow_right_of_le_one' hd hk)
      (mul_le_mul_right (S.geometric_stationary δ hd i y).1 _)
    _ ≤ _ := (mul_le_mul_right h _).trans gap

def L (δ : E) := δ^(S.h+S.G) * ENNReal.ofReal S.c * δ^(2*S.h)

theorem lower_average (δ : E) (hd : δ ≤ 1) (u y : Word) :
    S.L δ * raw P u * read δ y (raw P) ≤ read δ y (fun w => raw P (u++w)) := by
  apply (ENNReal.mul_le_mul_iff_right S.h_ne (ENNReal.natCast_ne_top _)).mp
  rw [S.read_average]
  calc
    _ = (S.L δ * read δ y (raw P)) * ((S.h:E)*raw P u) := by ac_rfl
    _ = ∑ i, (S.L δ * read δ y (raw P)) * S.F i u := by rw [S.average_raw,Finset.mul_sum]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = S.L δ * S.F i u * read δ y (raw P) := by ac_rfl
        _ ≤ _ := S.conditional_lower δ hd i u y

theorem retained_lower (δ : E) (hd : δ ≤ 1) (x y : Word) :
    S.L δ * read δ x (raw P) * read δ y (raw P) ≤ read δ (x++y) (raw P) := by
  rw [read_append,mul_right_comm,← read_smul]
  exact read_mono δ x (fun u => (by simpa only [mul_right_comm _ (read δ y (raw P))] using S.lower_average δ hd u y))

/-- Conditioning on a raw word in a known phase bounds its unmarked future trace by a fixed
multiple of the same word probability in that phase times the stationary retained law. -/
theorem conditional_upper {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hp : Stationary P)
    (letters : ∀ b : Bool, 0 < mass P [b]) :
    ∃ B : E, B ≠ ⊤ ∧ ∀ (i : Fin S.h) u y, read (ENNReal.ofReal d) y (fun w => S.F i (u++w)) ≤
      B * S.F i u * read (ENNReal.ofReal d) y (raw P) := by
  let δ := ENNReal.ofReal d
  let Q := fun y => read δ y (raw P)
  have dp : 0 < δ := ENNReal.ofReal_pos.mpr hd0
  have d1 : δ < 1 := by simpa [δ] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd0.le).mpr hd1
  let a := min 1 (S.L δ) * min (raw P [false]) (raw P [true])
  have lp : S.L δ ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ dp.ne') (ENNReal.ofReal_pos.mpr S.lower_pos).ne') (pow_ne_zero _ dp.ne')
  have ap : a ≠ 0 := mul_ne_zero (lt_min zero_lt_one (pos_iff_ne_zero.mpr lp)).ne'
    (lt_min (ENNReal.ofReal_pos.mpr (letters false)) (ENNReal.ofReal_pos.mpr (letters true))).ne'
  have a1 : a ≤ 1 := (mul_le_mul' (min_le_left ..) ((min_le_left ..).trans
    (show raw P [false] ≤ 1 by simpa [raw] using ENNReal.ofReal_le_ofReal (show mass P [false] ≤ 1 from (P _).property.2)))).trans (one_mul 1).le
  have shrink (b : Bool) (y : Word) : a*Q y ≤ Q (b::y) := by
    have bit : min (raw P [false]) (raw P [true]) ≤ raw P [b] := by cases b <;> first | apply min_le_left | apply min_le_right
    have cover := S.retained_lower δ d1.le [b] y
    rw [one_letter δ d1 _ (raw_left P hp) b] at cover
    exact (mul_le_mul_left (mul_le_mul' (min_le_right ..) bit) _).trans cover
  let N := S.h+S.G
  let U := ENNReal.ofReal S.C * (S.h:E)
  let B := U*(a^N)⁻¹
  have invFin : (a^N)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (pow_ne_zero _ ap)
  refine ⟨B,ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)) invFin,?_⟩
  intro i u y
  obtain ⟨k,hk,cmp⟩ := S.boundary i u
  apply bound_after_gap δ d1.le k
  · intro w; simpa only [← List.append_assoc] using S.right i (u++w)
  · intro j hj
    have bound (w : Word) : skip k (fun t => S.F i (u++t)) w ≤ (U*S.F i u)*raw P w :=
      (cmp w).2.trans <| (mul_le_mul_right (S.phase_le i w) _).trans_eq (by dsimp only [U]; ac_rfl)
    have h := read_mono δ (y.drop j) bound
    rw [read_smul] at h
    have low := drop_bound Q a a1 shrink y N j (hj.trans hk)
    have cancel := ENNReal.inv_mul_cancel (pow_ne_zero N ap) (ne_top_of_le_ne_top ENNReal.one_ne_top (pow_le_one₀ (zero_le) a1))
    have inv : Q (y.drop j) ≤ (a^N)⁻¹ * Q y := by simpa only [← mul_assoc,cancel,one_mul] using mul_le_mul_right low ((a^N)⁻¹)
    exact h.trans ((mul_le_mul_right inv (U*S.F i u)).trans_eq (by dsimp only [B,Q]; ac_rfl))

include S in
theorem averaged_upper {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hp : Stationary P)
    (letters : ∀ b : Bool, 0 < mass P [b]) :
    ∃ B : E, B ≠ ⊤ ∧ ∀ u y, read (ENNReal.ofReal d) y (fun w => raw P (u++w)) ≤
      B * raw P u * read (ENNReal.ofReal d) y (raw P) := by
  obtain ⟨B,fin,h⟩ := S.conditional_upper hd0 hd1 hp letters
  refine ⟨B,fin,fun u y => ?_⟩
  let Q := read (ENNReal.ofReal d) y (raw P)
  apply (ENNReal.mul_le_mul_iff_right S.h_ne (ENNReal.natCast_ne_top _)).mp
  rw [S.read_average]
  calc
    _ ≤ ∑ i, (B*Q)*S.F i u := Finset.sum_le_sum fun i _ => (h i u y).trans_eq (by dsimp only [Q]; ac_rfl)
    _ = _ := by rw [← Finset.mul_sum,← S.average_raw]; dsimp only [Q]; ac_rfl

include S in
/-- Uniform two-sided comparison at adjacent retained word boundaries, in the
stationary average of an arbitrary finite cycle of aligned sources. -/
theorem retained_product {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hp : Stationary P)
    (letters : ∀ b : Bool, 0 < mass P [b]) :
    ∃ l U : ℝ, 0 < l ∧ 0 < U ∧ ∀ x y,
      l * retained d P x * retained d P y ≤ retained d P (x++y) ∧
      retained d P (x++y) ≤ U * retained d P x * retained d P y := by
  let δ := ENNReal.ofReal d
  let Q := fun w => read δ w (raw P)
  have dp : 0 < δ := ENNReal.ofReal_pos.mpr hd0
  have d1 : δ < 1 := by simpa [δ] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd0.le).mpr hd1
  have lp : S.L δ ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ dp.ne') (ENNReal.ofReal_pos.mpr S.lower_pos).ne') (pow_ne_zero _ dp.ne')
  have lf : S.L δ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  obtain ⟨B,bf,h⟩ := S.averaged_upper hd0 hd1 hp letters
  refine ⟨(S.L δ).toReal,max 1 B.toReal,ENNReal.toReal_pos lp lf,lt_of_lt_of_le zero_lt_one (le_max_left ..),fun x y => ?_⟩
  have fin (w : Word) : Q w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (read_le_empty δ d1 _ (raw_right P hp) w)
  constructor
  · have lo := ENNReal.toReal_mono (fin (x++y)) (S.retained_lower δ d1.le x y)
    simpa only [ENNReal.toReal_mul,retained,δ] using lo
  · have ub : Q (x++y) ≤ (B*Q y)*Q x := by
      change read δ (x++y) (raw P) ≤ (B*Q y)*read δ x (raw P)
      rw [read_append, ← read_smul]
      exact read_mono δ x (fun u => (h u y).trans_eq (by dsimp only [Q,δ]; ac_rfl))
    have high := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top bf (fin y)) (fin x)) ub
    simp only [ENNReal.toReal_mul,mul_right_comm B.toReal] at high
    exact high.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)

/-- In an arbitrary finite exterior with a fixed starting phase, domination
is uniform in the raw conditioning word, exterior length and retained offset. -/
theorem offset_control {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hp : Stationary P)
    (letters : ∀ b : Bool, 0 < mass P [b]) :
    ∃ B : ℝ, 0 < B ∧ ∀ (i : Fin S.h) u y n o,
      offsetMass d (S.phases i) u n o y ≤ B*mass (S.phases i) u*retained d P y := by
  obtain ⟨B,bf,h⟩ := S.conditional_upper hd0 hd1 hp letters
  let δ := ENNReal.ofReal d
  have d1 : δ < 1 := by simpa [δ] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd0.le).mpr hd1
  refine ⟨max 1 B.toReal, lt_of_lt_of_le zero_lt_one (le_max_left ..),fun i u y n o => ?_⟩
  let f := fun w => S.F i (u++w)
  have cons (w) : f (w++[false])+f (w++[true])=f w := by simpa only [f,← List.append_assoc] using S.right i (u++w)
  have ub : offsetWindow δ n o f y ≤ B*S.F i u*read δ y (raw P) := calc
    _ ≤ exactSum o (fun t => (B*S.F i u)*read δ (t++y) (raw P)) :=
      exactSum_mono o fun t => (prefixWindow_le_read δ d1.le n f cons (t++y)).trans (h i u (t++y))
    _ = _ := by
      rw [exactSum_smul]
      exact congrArg (fun x => B*S.F i u*x) (exactSum_left o (fun v => read δ v (raw P)) (read_left δ d1 _ (raw_left P hp)) y)
  have fin : read δ y (raw P) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (read_le_empty δ d1 _ (raw_right P hp) y)
  have bd := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top bf ENNReal.ofReal_ne_top) fin) ub
  change (offsetWindow (ENNReal.ofReal d) n o (fun w => raw (S.phases i) (u++w)) y).toReal ≤ _ at bd
  rw [← offsetMass_eq hd0.le hd1.le] at bd
  have nn : 0 ≤ offsetMass d (S.phases i) u n o y := Finset.sum_nonneg fun x _ => mul_nonneg (S.nn i _)
    (Channel.expect_nonneg _ _ hd0.le (sub_nonneg.mpr hd1.le) _ _ (fun z => by unfold markedAt; split <;> norm_num))
  simp only [ENNReal.toReal_ofReal nn, ENNReal.toReal_mul, ENNReal.toReal_ofReal (S.nn i u)] at bd
  exact bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (S.nn i u)) ENNReal.toReal_nonneg)

theorem output_le {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hp : Stationary P)
    (i : Fin S.h) (n : ℕ) (y : Word) :
    Information.outputMass d (1-d) (marginal (S.phases i) n) y ≤ (S.h:ℝ)*retained d P y := by
  have bound (w : Word) : mass (S.phases i) w ≤ (S.h:ℝ)*mass P w := by
    have r := S.phase_le i w
    have b := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) r
    simpa only [F,raw,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (S.nn i w),
      ENNReal.toReal_ofReal (show 0 ≤ mass P w from (P _).property.1)] using b
  calc
    _ ≤ (S.h:ℝ)*Information.outputMass d (1-d) (marginal P n) y := by
      rw [Information.outputMass,Information.outputMass,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (bound _) (Channel.row_nonneg _ _ hd0 (sub_nonneg.mpr hd1.le) _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (outputMass_le_retained hd0 hd1.le P hp n y hd1) (Nat.cast_nonneg _)

end
end BDC.CyclicGeometry.System
