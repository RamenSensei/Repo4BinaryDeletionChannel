import BDC.Source
import Mathlib.Analysis.SpecificLimits.Basic

/-! Stationary thinning in retained time. A gap of k deleted letters has
geometric weight (1-d)d^k. Summing over the missing raw bits uses cylinder
probabilities, so no independence assumptions on the source enter this definition. -/
namespace BDC.Thinning
open BDC.Cylinders
open scoped ENNReal
noncomputable section

abbrev E := ℝ≥0∞

/-- Sum over all binary words of exactly n letters. -/
def exactSum : ℕ → (Word → E) → E
  | 0, f => f []
  | n+1, f => exactSum n (fun u => f (false :: u)) + exactSum n (fun u => f (true :: u))

theorem exactSum_mono (n : ℕ) {f h : Word → E} (le : ∀ w, f w ≤ h w) :
    exactSum n f ≤ exactSum n h := by
  induction n generalizing f h with
  | zero => exact le []
  | succ n ih => exact add_le_add (ih fun w => le (false::w)) (ih fun w => le (true::w))

theorem exactSum_add (n : ℕ) (f h : Word → E) :
    exactSum n (fun w => f w+h w) = exactSum n f + exactSum n h := by
  induction n generalizing f h with
  | zero => rfl
  | succ n ih => simp only [exactSum, ih]; ac_rfl

theorem exactSum_smul (n : ℕ) (c : E) (f : Word → E) :
    exactSum n (fun w => c*f w) = c * exactSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [exactSum, ih, mul_add]

theorem exactSum_append (g k : ℕ) (f : Word → E) :
    exactSum (g+k) f = exactSum g (fun z => exactSum k (fun t => f (z++t))) := by
  induction g generalizing f with
  | zero => simp [exactSum]
  | succ g ih => simp only [Nat.succ_add, exactSum, ih, List.cons_append]

theorem exactSum_tsum (n : ℕ) (f : ℕ → Word → E) :
    exactSum n (fun w => ∑' k, f k w) = ∑' k, exactSum n (f k) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [exactSum, ih, ENNReal.tsum_add]

/-- Joint probability that geometric sampling of a raw continuation yields the
specified trace prefix, with raw cylinder masses supplied by F. -/
def read (d : E) : Word → (Word → E) → E
  | [], F => F []
  | a::y, F => ∑' k : ℕ, (1-d)*d^k *
      exactSum k (fun z => read d y (fun t => F (z ++ a :: t)))

def raw (P : Family) (w : Word) : E := ENNReal.ofReal (mass P w)

def retained (d : ℝ) (P : Family) (y : Word) : ℝ :=
  (read (ENNReal.ofReal d) y (raw P)).toReal

theorem read_mono (d : E) (y : Word) {F H : Word → E} (h : ∀ w, F w ≤ H w) :
    read d y F ≤ read d y H := by
  induction y generalizing F H with
  | nil => exact h []
  | cons a y ih =>
    apply ENNReal.tsum_le_tsum
    intro k
    exact mul_le_mul_right (exactSum_mono k fun z => ih fun t => h (z++a::t)) _

theorem read_smul (d : E) (y : Word) (c : E) (F : Word → E) :
    read d y (fun w => c*F w) = c*read d y F := by
  induction y generalizing F with
  | nil => rfl
  | cons a y ih =>
    simp only [read, ih, exactSum_smul, mul_left_comm ((1-d)*_), ENNReal.tsum_mul_left]

theorem read_add (d : E) (y : Word) (F H : Word → E) :
    read d y (fun w => F w + H w) = read d y F + read d y H := by
  induction y generalizing F H with
  | nil => rfl
  | cons a y ih => simp only [read, ih, exactSum_add, mul_add, ENNReal.tsum_add]

theorem read_exactSum (d : E) (y : Word) (n : ℕ) (F : Word → Word → E) :
    read d y (fun t => exactSum n (fun z => F z t)) = exactSum n (fun z => read d y (F z)) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => simp only [exactSum, read_add, ih]

theorem read_append (d : E) (x y : Word) (F : Word → E) :
    read d (x++y) F = read d x (fun u => read d y (fun v => F (u++v))) := by
  induction x generalizing F with
  | nil => simp [read]
  | cons a x ih => simp only [List.cons_append, read, ih, List.append_assoc]

/-- Force the first g raw sites to be deleted, preserving a lower bound. -/
theorem force_gap (d : E) (g : ℕ) (a : Bool) (y : Word) (F : Word → E) :
    d^g * read d (a::y) (fun w => exactSum g (fun z => F (z++w))) ≤ read d (a::y) F := by
  let term (k : ℕ) := (1-d)*d^k*exactSum k (fun z => read d y (fun t => F (z++a::t)))
  change _ ≤ ∑' k, term k
  calc
    _ = ∑' k, term (k+g) := by
      rw [read, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro k
      simp only [term, pow_add, read_exactSum]
      rw [Nat.add_comm k g, exactSum_append]
      have swap (i j : ℕ) (f : Word → Word → E) :
          exactSum i (fun s => exactSum j (fun t => f s t)) =
          exactSum j (fun t => exactSum i (fun s => f s t)) := by
        induction i generalizing f with
        | zero => rfl
        | succ i ih => simp only [exactSum, ih, exactSum_add]
      rw [swap g k]
      simp only [List.append_assoc]
      ac_rfl
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h => Nat.add_right_cancel h : Function.Injective (fun k : ℕ => k+g)) term

/-- The lower half of TIT Lemma 2 in the unphased case, for genuine nonempty
retained suffixes. The only source comparison is across one fixed raw gap. -/
theorem retained_lower (d c : E) (g : ℕ) (F : Word → E)
    (rawLower : ∀ u v, c * F u * F v ≤ exactSum g (fun z => F (u++z++v)))
    (x : Word) (a : Bool) (y : Word) :
    (d^g * c) * read d x F * read d (a::y) F ≤ read d (x++a::y) F := by
  rw [read_append]
  calc
    _ = read d x (fun u => (d^g * (c*F u)) * read d (a::y) F) := by
      have h : (fun u => (d^g * (c*F u)) * read d (a::y) F) =
          fun u => (d^g*c*read d (a::y) F)*F u := by funext u; ac_rfl
      rw [h, read_smul]; ac_rfl
    _ ≤ _ := by
      apply read_mono
      intro u
      calc
        _ = d^g * read d (a::y) (fun v => (c*F u)*F v) := by rw [read_smul]; ac_rfl
        _ ≤ _ := mul_le_mul_right (read_mono d _ (rawLower u)) _
        _ ≤ _ := by simpa only [List.append_assoc] using force_gap d g a y (fun w => F (u++w))

theorem exactSum_fin (n : ℕ) (f : Word → E) :
    exactSum n f = ∑ z : Fin n → Bool, f (List.ofFn z) := by
  induction n generalizing f with
  | zero => simp [exactSum]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    rw [← e.sum_comp (fun z => f (List.ofFn z)), Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [e, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, exactSum, ih]
    ac_rfl

theorem raw_right (P : Family) (h : Stationary P) (u : Word) :
    raw P (u++[false]) + raw P (u++[true]) = raw P u := by
  unfold raw
  rw [h.2.2 u]
  exact (ENNReal.ofReal_add (p := mass P (u++[false])) (q := mass P (u++[true])) (P _).property.1 (P _).property.1).symm

theorem raw_left (P : Family) (h : Stationary P) (u : Word) :
    raw P (false::u) + raw P (true::u) = raw P u := by
  unfold raw
  rw [h.2.1 u]
  exact (ENNReal.ofReal_add (p := mass P (false::u)) (q := mass P (true::u)) (P _).property.1 (P _).property.1).symm

theorem exactSum_right (n : ℕ) (F : Word → E)
    (h : ∀ u, F (u++[false]) + F (u++[true]) = F u) (u : Word) :
    exactSum n (fun z => F (u++z)) = F u := by
  induction n generalizing u with
  | zero => simp [exactSum]
  | succ n ih =>
    change exactSum n (fun z => F (u ++ false :: z)) + exactSum n (fun z => F (u ++ true :: z)) = F u
    have e := congrArg₂ (·+·) (ih (u++[false])) (ih (u++[true]))
    simpa only [List.append_assoc, List.singleton_append] using e.trans (h u)

theorem exactSum_left (n : ℕ) (F : Word → E) (h : ∀ u, F (false::u)+F (true::u)=F u) (u : Word) :
    exactSum n (fun z => F (z++u)) = F u := by
  induction n with
  | zero => simp [exactSum]
  | succ n ih =>
    change exactSum n (fun z => F (false :: (z++u))) + exactSum n (fun z => F (true :: (z++u))) = F u
    simpa only [← exactSum_add, h] using ih

theorem geometric_weights (d : E) (hd : d < 1) :
    (∑' k : ℕ, (1-d)*d^k) = 1 := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_inv_cancel (tsub_pos_of_lt hd).ne' (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)

theorem one_survivor (d : E) (hd : d < 1) (F : Word → E)
    (h : ∀ u, F (u++[false]) + F (u++[true]) = F u) (u : Word) :
    read d [false] (fun v => F (u++v)) + read d [true] (fun v => F (u++v)) = F u := by
  simp only [read, ← ENNReal.tsum_add, ← mul_add, ← exactSum_add]
  have step (k : ℕ) : exactSum k (fun z => F (u ++ (z++[false])) + F (u ++ (z++[true]))) = F u := by
    simp only [← List.append_assoc, h]
    exact exactSum_right k F h u
  simp only [step, ENNReal.tsum_mul_right, geometric_weights d hd, one_mul]

theorem read_right (d : E) (hd : d < 1) (F : Word → E)
    (h : ∀ u, F (u++[false]) + F (u++[true]) = F u) (y : Word) :
    read d (y++[false]) F + read d (y++[true]) F = read d y F := by
  simp only [read_append, ← read_add, one_survivor d hd F h]

theorem read_left (d : E) (hd : d < 1) (F : Word → E)
    (h : ∀ u, F (false::u)+F (true::u) = F u) (y : Word) :
    read d (false::y) F + read d (true::y) F = read d y F := by
  simp only [read, ← ENNReal.tsum_add, ← mul_add, ← exactSum_add, ← read_add]
  have step (k : ℕ) :
      exactSum k (fun z => read d y (fun t => F (z++false::t) + F (z++true::t))) = read d y F := by
    rw [← read_exactSum]
    congr 1
    funext t
    rw [exactSum_add, exactSum_left k F h (false::t), exactSum_left k F h (true::t), h]
  simp only [step, ENNReal.tsum_mul_right, geometric_weights d hd, one_mul]

theorem read_le_empty (d : E) (hd : d < 1) (F : Word → E)
    (h : ∀ u, F (u++[false]) + F (u++[true]) = F u) (y : Word) : read d y F ≤ F [] := by
  induction y using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton ys a ih =>
    have e := read_right d hd F h ys
    cases a
    · exact (self_le_add_right _ _).trans (e.le.trans ih)
    · exact (self_le_add_left _ _).trans (e.le.trans ih)

theorem retainedFamily_exists {d : ℝ} (hd0 : 0 ≤ d) (hd : d < 1) (P : Family) (hP : Stationary P) :
    ∃ Q : Family, Stationary Q ∧ ∀ y, mass Q y = retained d P y := by
  let δ := ENNReal.ofReal d
  have hd' : δ < 1 := by simpa [δ] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd0).mpr hd
  have bound (y : Word) : read δ y (raw P) ≤ 1 := by
    simpa [raw,hP.1] using read_le_empty δ hd' (raw P) (raw_right P hP) y
  have finite (y : Word) := ne_top_of_le_ne_top ENNReal.one_ne_top (bound y)
  let Q : Family := fun y => ⟨retained d P y, ENNReal.toReal_nonneg, by
    simpa only [retained, δ, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (bound y)⟩
  refine ⟨Q, ⟨?_, ?_, ?_⟩, fun _ => rfl⟩
  · change (ENNReal.ofReal (mass P [])).toReal = 1
    rw [hP.1]; simp
  · intro w
    exact (congrArg ENNReal.toReal (read_left δ hd' (raw P) (raw_left P hP) w)).symm.trans
      (ENNReal.toReal_add (finite _) (finite _))
  · intro w
    exact (congrArg ENNReal.toReal (read_right δ hd' (raw P) (raw_right P hP) w)).symm.trans
      (ENNReal.toReal_add (finite _) (finite _))

end
end BDC.Thinning
