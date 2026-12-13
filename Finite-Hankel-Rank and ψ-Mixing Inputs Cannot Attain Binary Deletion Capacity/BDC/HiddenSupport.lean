import BDC.HiddenMarkov
import Mathlib.Data.Fintype.Pigeonhole

/-! A finite nonnegative realization has only finitely many residual supports. -/
namespace BDC.HiddenSupport
open BDC.Cylinders Matrix BDC.HiddenMarkov

private theorem word_nonneg {s : ℕ} (A : Bool → Matrix (Fin s) (Fin s) ℝ)
    (ha : ∀ b i j, 0 ≤ A b i j) (w : Word) (i j : Fin s) : 0 ≤ matrixWord A w i j := by
  induction w generalizing i j with
  | nil => simp only [matrixWord, Matrix.one_apply]; split <;> norm_num
  | cons b w ih =>
    rw [matrixWord, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ha b i k) (ih k j)

/-- Two nonnegative rows with the same support vanish on the same
nonnegative columns. A diagonal zero pattern would require infinitely
many such supports in a finite state space. -/
theorem no_nonnegative_terminal (P : Family) (u v : ℕ → Word)
    (diag : ∀ m n, mass P (u m ++ v n) = 0 ↔ m = n)
    {s : ℕ} (start β : Fin s → ℝ) (A : Bool → Matrix (Fin s) (Fin s) ℝ)
    (hs : ∀ i, 0 ≤ start i) (hβ : ∀ i, 0 ≤ β i) (ha : ∀ b i j, 0 ≤ A b i j)
    (repr : ∀ w, mass P w = dotProduct start ((matrixWord A w).mulVec β)) : False := by
  classical
  let row (m : ℕ) := vecMul start (matrixWord A (u m))
  let col (n : ℕ) := (matrixWord A (v n)).mulVec β
  have rows (m : ℕ) (i : Fin s) : 0 ≤ row m i := by
    change 0 ≤ ∑ j : Fin s, start j * matrixWord A (u m) j i
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hs j) (word_nonneg A ha (u m) j i)
  have cols (n : ℕ) (i : Fin s) : 0 ≤ col n i := by
    change 0 ≤ ∑ j : Fin s, matrixWord A (v n) i j * β j
    exact Finset.sum_nonneg fun j _ => mul_nonneg (word_nonneg A ha (v n) i j) (hβ j)
  have zero_iff (m n : ℕ) : mass P (u m ++ v n) = 0 ↔ ∀ i, row m i = 0 ∨ col n i = 0 := by
    rw [repr, HiddenMarkov.append, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    change (∑ i, row m i * col n i) = 0 ↔ _
    rw [Fintype.sum_eq_zero_iff_of_nonneg fun i => mul_nonneg (rows m i) (cols n i)]
    simp only [funext_iff, Pi.zero_apply, mul_eq_zero]
  let zeros (m : ℕ) : Finset (Fin s) := Finset.univ.filter (fun i => row m i = 0)
  obtain ⟨m,n,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite zeros
  have agree (i : Fin s) : row m i = 0 ↔ row n i = 0 := by
    have h : i ∈ zeros m ↔ i ∈ zeros n := by rw [eq]
    simpa [zeros] using h
  apply ne
  apply (diag m n).mp
  apply (zero_iff m n).mpr
  intro i
  exact ((zero_iff n n).mp ((diag n n).mpr rfl) i).imp (agree i).mpr id

/-- An infinite diagonal-zero, off-diagonal-positive pattern of prefix–suffix
probabilities excludes every finite-state nonnegative hidden Markov realization. -/
theorem no_nonnegative_realization (P : Family) (u v : ℕ → Word)
    (diag : ∀ m n, mass P (u m ++ v n) = 0 ↔ m = n)
    {s : ℕ} (start : Fin s → ℝ) (A : Bool → Matrix (Fin s) (Fin s) ℝ)
    (hs : ∀ i, 0 ≤ start i) (ha : ∀ b i j, 0 ≤ A b i j)
    (repr : ∀ w, mass P w = dotProduct start ((matrixWord A w).mulVec (fun _ => 1))) : False :=
  no_nonnegative_terminal P u v diag start (fun _ => 1) A hs (fun _ => zero_le_one) ha repr

end BDC.HiddenSupport
