import BDC.RowSplit

/-! Alternating binary runs, with zero-length runs erased automatically by
ordinary word concatenation. `encoded` is the actual unmarked output word. -/
namespace BDC.AlternatingRuns
open BDC.Subadditivity BDC.Information
open scoped BigOperators

abbrev Counts (n B : ℕ) := Fin n → Fin (B+1)

def word {B : ℕ} (b : Bool) : {n : ℕ} → Counts n B → List Bool
  | 0, _ => []
  | n+1, a => List.replicate (a 0).val b ++ word (!b) (Fin.tail a)

@[simp] theorem word_nil {B : ℕ} (b : Bool) (a : Counts 0 B) : word b a = [] := rfl

@[simp] theorem word_cons {n B : ℕ} (b : Bool) (j : Fin (B+1)) (a : Counts n B) :
    word b (Fin.cons j a) = List.replicate j.val b ++ word (!b) a := by simp [word,Fin.tail]

def observed {n B : ℕ} (a : Counts n B) := word false a

theorem word_length {n B : ℕ} (b : Bool) (a : Counts n B) : (word b a).length=∑ i,(a i).val := by
  induction n generalizing b with
  | zero => simp
  | succ n ih => rw [word,List.length_append,List.length_replicate,ih,Fin.sum_univ_succ];rfl

theorem observed_length {n B : ℕ} (a : Counts n B) : (observed a).length=∑ i,(a i).val := word_length false a

theorem observed_length_le {n B : ℕ} (a : Counts n B) : (observed a).length≤n*B := by
  rw [observed_length]
  exact (Finset.sum_le_sum (g:=fun _ => B) fun i _ => Nat.le_of_lt_succ (a i).isLt).trans_eq (by simp)

def encoded {n B : ℕ} (a : Counts n B) : Out (n*B) := encode (n*B) (observed a)

theorem decode {n B : ℕ} (a : Counts n B) : BDC.Subadditivity.word (n*B) (encoded a)=observed a :=
  word_encode _ _ (observed_length_le a)

end BDC.AlternatingRuns
