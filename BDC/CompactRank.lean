import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith
import BDC.Rank

/-! TIT §§VI.A and VII.D, at the level of stationary cylinder probabilities.
The compactness argument uses the finite-minor formulation of the rank bound.
The upper semicontinuity and pointwise strictness required in the gap corollary
are explicit hypotheses. -/
namespace BDC.Cylinders

open Set

abbrev Word := List Bool
abbrev Mass := Icc (0 : ℝ) 1
abbrev Family := Word → Mass

def mass (P : Family) (w : Word) : ℝ := P w

/-- Left and right cylinder identities express stationarity and consistency. -/
def Stationary (P : Family) : Prop :=
  mass P [] = 1 ∧
  (∀ w, mass P w = mass P (false :: w) + mass P (true :: w)) ∧
  (∀ w, mass P w = mass P (w ++ [false]) + mass P (w ++ [true]))

private theorem mass_continuous (w : Word) : Continuous (fun P => mass P w) :=
  continuous_subtype_val.comp (continuous_apply w)

theorem stationary_closed : IsClosed {P : Family | Stationary P} := by
  simp only [Stationary, ofPred_and, ofPred_forall]
  exact (isClosed_eq (mass_continuous []) continuous_const).inter
    ((isClosed_iInter fun w => isClosed_eq (mass_continuous w)
      ((mass_continuous (false :: w)).add (mass_continuous (true :: w)))).inter
     (isClosed_iInter fun w => isClosed_eq (mass_continuous w)
      ((mass_continuous (w ++ [false])).add (mass_continuous (w ++ [true])))))

/-- An arbitrary finite minor of the full binary word Hankel matrix, including the empty word. -/
def hankelMinor {n : Nat} (P : Family) (u v : Fin n → Word) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => mass P (u i ++ v j)

/-- Rank-at-most criterion in terms of all real minors of order s+1. -/
def MinorsVanish (s : Nat) (P : Family) : Prop :=
  ∀ u v : Fin (s + 1) → Word, (hankelMinor P u v).det = 0

theorem vanishing_minors_closed (s : Nat) : IsClosed {P : Family | MinorsVanish s P} := by
  simp only [MinorsVanish, ofPred_forall]
  exact isClosed_iInter fun u => isClosed_iInter fun v =>
    isClosed_eq ((continuous_matrix fun i j => mass_continuous (u i ++ v j)).matrix_det)
      continuous_const

theorem bounded_stationary_compact (s : Nat) :
    IsCompact {P : Family | Stationary P ∧ MinorsVanish s P} :=
  (stationary_closed.inter (vanishing_minors_closed s)).isCompact

/-- Given upper semicontinuity and a pointwise strict upper bound, one gap works
    simultaneously for all stationary cylinder families of bounded Hankel minors. -/
theorem uniform_gap_of_pointwise (s : Nat) (rate : Family → ℝ) (capacity : ℝ)
    (usc : UpperSemicontinuousOn rate {P | Stationary P ∧ MinorsVanish s P})
    (strict : ∀ P, Stationary P → MinorsVanish s P → rate P < capacity) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ P, Stationary P → MinorsVanish s P → rate P ≤ capacity - κ := by
  let S := {P : Family | Stationary P ∧ MinorsVanish s P}
  by_cases ne : S.Nonempty
  · obtain ⟨best, hb, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn ne
      (bounded_stationary_compact s) usc
    refine ⟨capacity - rate best, sub_pos.mpr (strict best hb.1 hb.2), ?_⟩
    intro P hP hs
    simpa using isMaxOn_iff.mp hmax P ⟨hP, hs⟩
  · exact ⟨1, zero_lt_one, fun P hP hs => False.elim (ne ⟨P, hP, hs⟩)⟩

theorem prefix_mass_le (P : Family) (hP : Stationary P) (w r : Word) :
    mass P (w ++ r) ≤ mass P w := by
  induction r generalizing w with
  | nil => simp
  | cons a r ih =>
    have step : mass P (w ++ [a]) ≤ mass P w := by
      rw [hP.2.2 w]
      cases a with
      | false => exact le_add_of_nonneg_right (P _).property.1
      | true => exact le_add_of_nonneg_left (P _).property.1
    exact (by simpa using ih (w ++ [a]) : mass P (w ++ a :: r) ≤ mass P (w ++ [a])).trans step

theorem suffix_mass_le (P : Family) (hP : Stationary P) (l w : Word) :
    mass P (l ++ w) ≤ mass P w := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have step : mass P (a :: (l ++ w)) ≤ mass P (l ++ w) := by
      rw [hP.2.1 (l ++ w)]
      cases a with
      | false => exact le_add_of_nonneg_right (P _).property.1
      | true => exact le_add_of_nonneg_left (P _).property.1
    exact step.trans ih

/-- The probability of a separated word pair is the sum over its unobserved gap.
    A fixed-gap lower product inequality supplies a periodic word with positive
    probability at every repetition count. -/
theorem periodic_of_lower_product (P : Family) (hP : Stationary P) (gap : Nat)
    (c : ℝ) (hc : 0 < c)
    (compare : ∀ u v : Word, c * mass P u * mass P v ≤
      ((BDC.Periodic.wordsOfLength [false, true] gap).map
        (fun b => mass P (u ++ b ++ v))).sum) :
    ∃ w : Word, w ≠ [] ∧ ∀ n, 0 < mass P (BDC.Periodic.wordPower w n) := by
  apply BDC.Periodic.periodic_of_fixed_gap [false, true] (by intro a; cases a <;> simp)
    (fun w => 0 < mass P w) (gap := gap)
  · intro l w r h
    exact (h.trans_le (prefix_mass_le P hP (l ++ w) r)).trans_le (suffix_mass_le P hP l w)
  · have one := hP.2.1 []
    rw [hP.1] at one
    by_cases h : 0 < mass P [false]
    · exact ⟨[false], by simp, h⟩
    · exact ⟨[true], by simp, by simpa using
        (show 0 < mass P (true :: []) by linarith)⟩
  · intro u v _ _ hu hv
    let words := BDC.Periodic.wordsOfLength [false, true] gap
    have positive : 0 < (words.map (fun b => mass P (u ++ b ++ v))).sum :=
      (mul_pos (mul_pos hc hu) hv).trans_le (compare u v)
    have witness (xs : List Word)
        (hp : 0 < (xs.map (fun b => mass P (u ++ b ++ v))).sum) :
        ∃ b ∈ xs, 0 < mass P (u ++ b ++ v) := by
      induction xs with
      | nil => simp at hp
      | cons b xs ih =>
        by_cases h : 0 < mass P (u ++ b ++ v)
        · exact ⟨b, by simp, h⟩
        · simp only [List.map_cons, List.sum_cons] at hp
          obtain ⟨z, hz, hz'⟩ := ih (by linarith)
          exact ⟨z, by simp [hz], hz'⟩
    obtain ⟨b,hb,hb'⟩ := witness words positive
    exact ⟨b, BDC.Periodic.length_of_mem_wordsOfLength [false, true] gap b hb, hb'⟩

end BDC.Cylinders
