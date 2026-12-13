import BDC.OperatorHankel
import BDC.Thinning
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! A concrete Banach realization on bounded raw-prefix functions. It needs no
positivity of individual cylinders: transitions out of null prefixes carry
zero weight. The signed linear operators here are tested against the actual
raw and retained cylinder functions. -/
namespace BDC.PrefixOperators

open BDC.Cylinders BDC.OperatorHankel BDC.Thinning BoundedContinuousFunction
open scoped ENNReal
noncomputable section

local instance : TopologicalSpace Word := ⊥
local instance : DiscreteTopology Word := ⟨rfl⟩
abbrev PrefixSpace := BoundedContinuousFunction Word ℝ
abbrev Op := PrefixSpace →L[ℝ] PrefixSpace

def prob (P : Family) (u : Word) (b : Bool) : ℝ := mass P (u ++ [b]) / mass P u

private theorem prob_nonneg (P : Family) (u : Word) (b : Bool) : 0 ≤ prob P u b :=
  div_nonneg (P _).property.1 (P _).property.1

private theorem prob_sum_le_one (P : Family) (hp : Stationary P) (u : Word) :
    prob P u false + prob P u true ≤ 1 := by
  rw [prob,prob,← add_div,← hp.2.2 u]
  exact div_self_le_one _

private theorem total_prob (P : Family) (hp : Stationary P) (u : Word) (b : Bool) :
    mass P u * prob P u b = mass P (u ++ [b]) := by
  by_cases zero : mass P u = 0
  · have h : mass P (u ++ [b]) = 0 :=
      le_antisymm ((prefix_mass_le P hp u [b]).trans zero.le) (P _).property.1
    simp [zero,h]
  · unfold prob
    field_simp

private def weight (P : Family) (hp : Stationary P) (b : Bool) : PrefixSpace :=
  ofNormedAddCommGroupDiscrete (fun u => prob P u b) 1 fun u => by
    rw [Real.norm_eq_abs,abs_of_nonneg (prob_nonneg _ _ _)]
    have h := prob_sum_le_one P hp u
    cases b <;> linarith [prob_nonneg P u true,prob_nonneg P u false]

def letterOp (P : Family) (hp : Stationary P) (b : Bool) : Op :=
  (ContinuousLinearMap.mul ℝ PrefixSpace (weight P hp b)).comp
    (compContinuousCLM ℝ ℝ (⟨fun u => u ++ [b],continuous_of_discreteTopology⟩ : C(Word, Word)))

theorem letter_apply (P : Family) (hp : Stationary P) (b : Bool) (f : PrefixSpace) (u : Word) :
    letterOp P hp b f u = prob P u b * f (u ++ [b]) := rfl

theorem contraction (P : Family) (hp : Stationary P) :
    ‖letterOp P hp false + letterOp P hp true‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg f)]
  intro u
  change |prob P u false * f (u ++ [false]) + prob P u true * f (u ++ [true])| ≤ ‖f‖
  calc
    _ ≤ |prob P u false * f (u ++ [false])| + |prob P u true * f (u ++ [true])| := abs_add_le .. 
    _ ≤ prob P u false * ‖f‖ + prob P u true * ‖f‖ := by
      simp only [abs_mul, abs_of_nonneg (prob_nonneg _ _ _)]
      exact add_le_add (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (prob_nonneg _ _ _))
        (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (prob_nonneg _ _ _))
    _ ≤ ‖f‖ := by rw [← add_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (prob_sum_le_one P hp u)

def evalAt (u : Word) (f : PrefixSpace) : Op →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ u).comp (ContinuousLinearMap.apply ℝ PrefixSpace f)

theorem weighted_raw (P : Family) (hp : Stationary P) (w u : Word) (f : PrefixSpace) :
    mass P u * (wordOp (letterOp P hp) w) f u = mass P (u ++ w) * f (u ++ w) := by
  induction w generalizing u with
  | nil => simp [wordOp]
  | cons a w ih =>
    change mass P u * (prob P u a * (wordOp (letterOp P hp) w) f (u ++ [a])) = _
    rw [← mul_assoc, total_prob P hp u a,ih]
    simp

theorem raw_representation (P : Family) (hp : Stationary P) (w : Word) :
    evalAt [] 1 (wordOp (letterOp P hp) w) = mass P w := by
  have h := weighted_raw P hp w [] 1
  simpa [evalAt,hp.1] using h

private def exactReal : Nat → (Word → ℝ) → ℝ
  | 0, f => f []
  | k+1, f => exactReal k (fun w => f (false :: w)) + exactReal k (fun w => f (true :: w))

private theorem weighted_total (P : Family) (hp : Stationary P) (k : ℕ) (u : Word) (f : PrefixSpace) :
    mass P u * ((letterOp P hp false + letterOp P hp true) ^ k) f u =
    exactReal k (fun z => mass P (u ++ z) * f (u ++ z)) := by
  induction k generalizing u with
  | zero => simp [exactReal]
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    let v := ((letterOp P hp false + letterOp P hp true) ^ k) f
    change mass P u * (prob P u false * v (u++[false]) + prob P u true * v (u++[true])) = _
    rw [mul_add, ← mul_assoc, ← mul_assoc, total_prob P hp u false, total_prob P hp u true]
    dsimp only [v]
    rw [ih,ih]
    simp [exactReal]

private theorem exactReal_congr (k : ℕ) {f g : Word → ℝ} (h : ∀ w, f w = g w) :
    exactReal k f = exactReal k g := by rw [funext h]

private theorem geom_read (P : Family) (hp : Stationary P) (d : ℝ) (hd : 0 ≤ d) (hd1 : d < 1)
    (a : Bool) (f : PrefixSpace) (u : Word) :
    mass P u * (retainOperators d hd hd1 (letterOp P hp) (contraction P hp) a) f u =
    ∑' k : ℕ, (1-d)*d^k * exactReal k (fun z =>
      mass P ((u ++ z) ++ [a]) * f ((u ++ z) ++ [a])) := by
  let T := letterOp P hp false + letterOp P hp true
  let D := d • T
  have hD : ‖D‖ < 1 := by
    change ‖d • T‖ < 1
    have bound (X : Type) [NormedRing X] [NormedAlgebra ℝ X] (z : X) :
        ‖d • z‖ ≤ ‖d‖ * ‖z‖ := norm_smul_le .. 
    exact (bound Op T).trans_lt (by
      rw [Real.norm_eq_abs,abs_of_nonneg hd]
      exact (mul_le_of_le_one_right hd (contraction P hp)).trans_lt hd1)
  let U := BDC.Resolvent.skipUnit D hD
  let obs : Op →L[ℝ] ℝ := ((1-d)*mass P u) • evalAt u (letterOp P hp a f)
  have series : HasSum (fun k : ℕ => obs (D ^ k)) (obs (U : Op)) := by
    have e := (hasSum_geom_series_inverse D hD).map obs obs.continuous
    rwa [NormedRing.inverse_one_sub D hD] at e
  calc
    _ = obs (U : Op) := by
      change mass P u * ((1-d) * ((U : Op) (letterOp P hp a f) u)) =
        ((1-d)*mass P u) * ((U : Op) (letterOp P hp a f) u)
      ring
    _ = ∑' k : ℕ, obs (D^k) := series.tsum_eq.symm
    _ = _ := by
      apply tsum_congr
      intro k
      have step := weighted_total P hp k u (letterOp P hp a f)
      have e : exactReal k (fun z => mass P (u++z) * (letterOp P hp a f) (u++z)) =
          exactReal k (fun z => mass P ((u++z)++[a]) * f ((u++z)++[a])) := by
        apply exactReal_congr
        intro z
        rw [letter_apply, ← mul_assoc, total_prob P hp]
      rw [← e, ← step]
      change obs ((d • T)^k) = _
      have powrule (E : Type) [NormedRing E] [NormedAlgebra ℝ E] (t : E) :
          (d • t)^k = d^k • t^k := smul_pow .. 
      rw [powrule Op T]
      change ((1-d)*mass P u) * (d^k * ((T^k) (letterOp P hp a f) u)) =
        (1-d)*d^k * (mass P u * ((T^k) (letterOp P hp a f) u))
      ring

private theorem exactSum_finite (k : ℕ) (F : Word → E) (h : ∀ w, F w ≠ ⊤) :
    exactSum k F ≠ ⊤ := by
  induction k generalizing F with
  | zero => exact h []
  | succ k ih => exact ENNReal.add_ne_top.mpr ⟨ih _ (fun w => h _),ih _ (fun w => h _)⟩

private theorem toReal_exactSum (k : ℕ) (F : Word → E) (h : ∀ w, F w ≠ ⊤) :
    (exactSum k F).toReal = exactReal k (fun w => (F w).toReal) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    change (_ + _ : E).toReal = _
    rw [ENNReal.toReal_add (exactSum_finite k _ (fun w => h (false :: w)))
      (exactSum_finite k _ (fun w => h (true :: w))), ih _ (fun w => h (false :: w)),
      ih _ (fun w => h (true :: w))]
    rfl

theorem weighted_retained (P : Family) (hp : Stationary P) (d : ℝ) (hd : 0 ≤ d) (hd1 : d < 1)
    (y u : Word) :
    mass P u * (wordOp (retainOperators d hd hd1 (letterOp P hp) (contraction P hp)) y) 1 u =
    (read (ENNReal.ofReal d) y (fun t => raw P (u++t))).toReal := by
  let δ := ENNReal.ofReal d
  have lt1 : δ < 1 := ENNReal.ofReal_lt_one.mpr hd1
  have finiteRead (y s : Word) : read δ y (fun t => raw P (s++t)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    simpa [raw] using read_le_empty δ lt1 (fun t => raw P (s++t))
      (fun z => by simpa [List.append_assoc] using raw_right P hp (s ++ z)) y
  let a := letterOp P hp
  let b := retainOperators d hd hd1 a (contraction P hp)
  induction y generalizing u with
  | nil => simp [wordOp,BDC.Thinning.read,raw,ENNReal.toReal_ofReal (show 0 ≤ mass P u from (P _).property.1)]
  | cons bit y ih =>
    change mass P u * (b bit) ((wordOp b y) 1) u = (read δ (bit::y) _).toReal
    rw [geom_read P hp d hd hd1 bit ((wordOp b y) 1) u,BDC.Thinning.read]
    let F (z : Word) := read δ y (fun t => raw P (u ++ (z ++ bit :: t)))
    have hh (z : Word) : F z ≠ ⊤ := by
      simpa [F,List.append_assoc] using finiteRead y ((u++z)++[bit])
    change _ = (∑' k : ℕ, (1-δ)*δ^k * exactSum k F).toReal
    rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (exactSum_finite k F hh))]
    apply tsum_congr
    intro k
    simp only [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le lt1.le ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_ofReal hd, δ, toReal_exactSum k F hh]
    congr 1
    apply exactReal_congr
    intro z
    simpa [F,List.append_assoc] using ih ((u++z)++[bit])

theorem retained_representation (P : Family) (hp : Stationary P) (d : ℝ) (hd : 0 ≤ d) (hd1 : d < 1)
    (y : Word) :
    evalAt [] 1 (wordOp (retainOperators d hd hd1 (letterOp P hp) (contraction P hp)) y)
      = retained d P y := by
  simpa [evalAt,hp.1,retained] using weighted_retained P hp d hd hd1 y []

/-- TIT §VII.C for actual stationary raw and retained binary cylinder families.
The finite minor criterion is equivalent to cardinal real Hankel rank at most s. -/
theorem retained_rank_bound_iff (P Q : Family) (hp : Stationary P) (d : ℝ)
    (hd : 0 ≤ d) (hd1 : d < 1) (hq : ∀ w, mass Q w = retained d P w) (s : Nat) :
    (hankelMatrix Q).cRank ≤ s ↔ (hankelMatrix P).cRank ≤ s := by
  rw [← minorsVanish_iff_hankelRank_le, ← minorsVanish_iff_hankelRank_le]
  have h := (thinning_minors_iff d hd hd1 (letterOp P hp) (contraction P hp) (evalAt [] 1) s).symm
  simpa only [MinorsVanish,hankelMinor,hq,raw_representation,retained_representation] using h

/-- Actual stationary thinning preserves the real cardinal word Hankel rank.
The range of columns is countable for a binary alphabet, including when
the rank is infinite. -/
theorem exists_retained_same_rank (P : Family) (hp : Stationary P) (d : ℝ)
    (hd : 0 ≤ d) (hd1 : d < 1) :
    ∃ Q : Family, Stationary Q ∧ (∀ w, mass Q w = retained d P w) ∧
      (hankelMatrix Q).cRank = (hankelMatrix P).cRank := by
  obtain ⟨Q,hQ,hq⟩ := retainedFamily_exists hd hd1 P hp
  refine ⟨Q,hQ,hq,?_⟩
  have countable_rank (X : Family) : (hankelMatrix X).cRank ≤ Cardinal.aleph0 :=
    (rank_span_le _).trans (Cardinal.mk_range_le.trans Cardinal.mk_le_aleph0)
  have bound := retained_rank_bound_iff P Q hp d hd hd1 hq
  apply le_antisymm
  · by_contra! h
    obtain ⟨n,hn⟩ := Cardinal.lt_aleph0.mp (h.trans_le (countable_rank Q))
    exact h.not_ge ((bound n).mpr hn.le |>.trans hn.ge)
  · by_contra! h
    obtain ⟨n,hn⟩ := Cardinal.lt_aleph0.mp (h.trans_le (countable_rank P))
    exact h.not_ge ((bound n).mp hn.le |>.trans hn.ge)

end
end BDC.PrefixOperators
