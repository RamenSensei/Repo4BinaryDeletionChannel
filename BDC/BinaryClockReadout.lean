import BDC.BinaryClock
import BDC.GramExample

/-! Read full synchronizing eight-bit blocks from the actual phase-averaged
four-letter source. The marker 111 determines the unique initial position. -/
namespace BDC.BinaryClockReadout
open BDC.BinaryClock Finset
open scoped BigOperators
noncomputable section

private theorem aligned_step (law : List Letter→ℝ) (past : List Letter) (a b : Letter)
    (w : List Bool) :
    weight law past 0 a (code b++w)=
      if a=b then ∑ x,weight law (past++[a]) 0 x w else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem no_marker (law : List Letter→ℝ) (past : List Letter) (s : Phase)
    (hs : s≠0) (a : Letter) (w : List Bool) :
    weight law past s a (true::true::true::w)=0 := by
  fin_cases s <;> first | exact False.elim (hs rfl) | fin_cases a <;> rfl

private theorem aligned (law : List Letter→ℝ)
    (right : ∀ L,(∑ a,law (L++[a]))=law L) (past L : List Letter) :
    (∑ a,weight law past 0 a (L.flatMap code)) = law (past++L) := by
  induction L generalizing past with
  | nil => simpa only [List.flatMap_nil,List.append_nil,weight] using right past
  | cons b L ih =>
    simp only [List.flatMap_cons,aligned_step,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simpa only [List.append_assoc,List.singleton_append] using ih (past++[b])

/-- The nonempty coded cylinder has exactly one of the eight clock phases.
Only right consistency is needed; no positivity assumption enters the algebra. -/
theorem coded (law : List Letter→ℝ)
    (right : ∀ L,(∑ a,law (L++[a]))=law L) (L : List Letter) (nonempty : L≠[]) :
    prob law (L.flatMap code)=law L/8 := by
  unfold prob
  rw [Finset.sum_eq_single (0 : Phase)]
  · simp only [aligned law right,List.nil_append]
  · intro s _ hs
    cases L with
    | nil => exact False.elim (nonempty rfl)
    | cons b v =>
      apply sum_eq_zero;intro a _
      exact no_marker law [] s hs a _
  · simp

/-- Concatenation of encoded words preserves exactly the vanishing pattern
of the four-letter source when at least one of the words is nonempty. -/
theorem append_zero_iff (law : List Letter→ℝ)
    (right : ∀ L,(∑ a,law (L++[a]))=law L) (u v : List Letter) (nonempty : u++v≠[]) :
    prob law (u.flatMap code++v.flatMap code)=0 ↔ law (u++v)=0 := by
  rw [←List.flatMap_append,coded law right _ nonempty]
  simp

/-- The specific zero diagonal and nonzero off-diagonal from the signed
four-letter process survive the binary encoding and uniform phase. -/
theorem gram_zero_iff (m n : ℕ) :
    prob GramExample.prob ((GramExample.«prefix» m).flatMap code ++ (GramExample.suffix n).flatMap code)=0 ↔ m=n := by
  apply (append_zero_iff GramExample.prob GramExample.sum_right _ _ ?_).trans (GramExample.zero_iff m n)
  simp [GramExample.suffix]

end
end BDC.BinaryClockReadout
