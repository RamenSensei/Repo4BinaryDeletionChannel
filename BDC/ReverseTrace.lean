import BDC.Outward
import BDC.FiniteMixing

namespace BDC.Thinning
open BDC.Cylinders BDC.Source BDC.FiniteMixing
open scoped ENNReal
noncomputable section

def bridge (d : E) (F : Word → E) := ∑' k : ℕ, (1-d)*d^k*exactSum k F

private theorem exactSum_end (n : ℕ) (F : Word → E) :
    exactSum (n+1) F = exactSum n (fun z => F (z++[false])+F (z++[true])) := by
  rw [exactSum_append]; rfl

theorem exactSum_rev (n : ℕ) (F : Word → E) :
    exactSum n (fun z => F z.reverse) = exactSum n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [exactSum_end n F]
    simp only [exactSum,List.reverse_cons, ← exactSum_add]
    exact ih (fun z => F (z++[false])+F (z++[true]))

private theorem read_tsum (d : E) (y : Word) (F : ℕ → Word → E) :
    read d y (fun w => ∑' i, F i w) = ∑' i, read d y (F i) := by
  induction y generalizing F with
  | nil => rfl
  | cons a y ih =>
    simp only [read,ih,exactSum_tsum,← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_comm

private theorem read_bridge (d : E) (y : Word) (F : Word → Word → E) :
    read d y (fun w => bridge d (fun z => F z w)) = bridge d (fun z => read d y (F z)) := by
  simp only [bridge,read_tsum,read_smul,read_exactSum]

/-- Force the first survivor at site zero. Only gaps between letters are random. -/
def anchored (d : E) : Word → (Word → E) → E
  | [], F => F []
  | a::y, F => read d y (fun w => F (a::w))

private theorem anchor_bridge (d : E) (y : Word) (F : Word → Word → E) :
    anchored d y (fun w => bridge d (fun z => F z w)) =
      bridge d (fun z => anchored d y (F z)) := by
  cases y with
  | nil => rfl
  | cons a y => exact read_bridge d y (fun z w=> F z (a::w))

private theorem anchor_end (d : E) (u : Word) (hu : u ≠ []) (b : Bool) (F : Word → E) :
    anchored d (u++[b]) F = anchored d u (fun w => bridge d (fun z => F (w++z++[b]))) := by
  cases u with
  | nil => contradiction
  | cons a u =>
    simp only [List.cons_append,anchored,read_append,read,bridge,List.append_nil,List.append_assoc]

theorem anchored_reverse (d : E) (u : Word) (F : Word → E) :
    anchored d u.reverse (fun w => F w.reverse) = anchored d u F := by
  induction u generalizing F with
  | nil => rfl
  | cons a u ih =>
    cases u with
    | nil => rfl
    | cons b v =>
      let y := b::v
      change anchored d (a::y).reverse (fun w=>F w.reverse) = anchored d (a::y) F
      rw [List.reverse_cons,anchor_end _ _ (by simp [y])]
      have rev (w : Word) : bridge d (fun z => F (w++z++[a]).reverse) =
          bridge d (fun z => F (a::(z++w.reverse))) := by
        simp only [bridge,List.reverse_append,List.reverse_singleton,List.singleton_append]
        congr 1; funext k; congr 1
        exact exactSum_rev k (fun z => F (a::(z++w.reverse)))
      simp only [rev]
      change anchored d y.reverse (fun w => (fun t => bridge d (fun z=>F (a::(z++t)))) w.reverse) = _
      exact (ih (fun t => bridge d (fun z=>F (a::(z++t))))).trans ((anchor_bridge d y (fun z w=>F (a::(z++w)))).trans rfl)

theorem stationary_anchor (d : E) (hd : d < 1) (F : Word → E)
    (left : ∀ w, F (false::w)+F (true::w)=F w) (u : Word) :
    read d u F = anchored d u F := by
  cases u with
  | nil => rfl
  | cons a y =>
    change (∑' k : ℕ, (1-d)*d^k*exactSum k (fun z => read d y (fun w => F (z++a::w)))) = _
    have eq (k : ℕ) : exactSum k (fun z => read d y (fun w => F (z++a::w))) =
        read d y (fun w => F (a::w)) := by
      rw [← read_exactSum]
      simp only [exactSum_left _ F left]
    simp only [eq,ENNReal.tsum_mul_right,geometric_weights d hd,one_mul,anchored]

theorem retained_reverse {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (P : Family) (hP : Stationary P) (y : Word) :
    retained d (reversed P) y.reverse = retained d P y := by
  let δ := ENNReal.ofReal d
  have hd : δ < 1 := by simpa [δ] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd0).mpr hd1
  unfold retained
  congr 1
  rw [stationary_anchor _ hd _ (raw_left _ (stationary_reverse P hP)), stationary_anchor _ hd _ (raw_left _ hP)]
  exact anchored_reverse δ y (raw P)

end
end BDC.Thinning
