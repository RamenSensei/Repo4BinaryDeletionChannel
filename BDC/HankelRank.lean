import BDC.CompactRank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-! Equivalence of the word minor test and the cardinal dimension of the real
    column span. This rank definition distinguishes infinite rank from zero. -/
namespace BDC.Cylinders

open Set Submodule

def hankelMatrix (P : Family) : Matrix Word Word ℝ :=
  Matrix.of fun u v => mass P (u ++ v)

theorem independent_generators {ι V : Type} [AddCommGroup V] [Module ℝ V]
    (v : ι → V) (n : Nat) (h : (n : Cardinal) ≤ Module.rank ℝ (span ℝ (range v))) :
    ∃ a : Fin n → ι, LinearIndependent ℝ (v ∘ a) := by
  obtain ⟨κ, a, _, spans, independent⟩ := exists_linearIndependent' ℝ v
  rw [← spans, rank_span independent, ← (Equiv.ofInjective _ independent.injective).cardinal_eq] at h
  have hk : Cardinal.mk (Fin n) ≤ Cardinal.mk κ := by simpa using h
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hk
  exact ⟨a ∘ e, independent.comp e e.injective⟩

/-- The order s+1 Hankel minors vanish exactly when the full real word Hankel
    matrix has column-space dimension at most s, with no stationarity assumption. -/
theorem minorsVanish_iff_hankelRank_le (s : Nat) (P : Family) :
    MinorsVanish s P ↔ (hankelMatrix P).cRank ≤ s := by
  classical
  constructor
  · intro hm
    by_contra! h
    have big : (↑(s + 1) : Cardinal) ≤ (hankelMatrix P).cRank := by
      simpa only [Nat.cast_add_one] using Cardinal.natCast_add_one_le_iff.mpr h
    obtain ⟨columns, hc⟩ := independent_generators (hankelMatrix P).col (s + 1) big
    let row : Word → Fin (s + 1) → ℝ := Function.swap ((hankelMatrix P).col ∘ columns)
    have spans : span ℝ (range row) = ⊤ := span_flip_eq_top_iff_linearIndependent.mpr hc
    have enough : (↑(s + 1) : Cardinal) ≤ Module.rank ℝ (span ℝ (range row)) := by
      rw [spans, rank_top, rank_fun']
      simp
    obtain ⟨rows, hr⟩ := independent_generators row (s + 1) enough
    have nonsingular : (hankelMinor P rows columns).Nonsingular :=
      Matrix.Nonsingular.of_linearIndependent_row hr
    exact Matrix.nonsingular_iff_det_ne_zero.mp nonsingular (hm rows columns)
  · intro h rows columns
    by_contra hdet
    have hc := Matrix.linearIndependent_cols_of_det_ne_zero hdet
    have hr : (hankelMinor P rows columns).cRank = ↑(s + 1) := by
      rw [Matrix.cRank, rank_span hc, ← (Equiv.ofInjective _ hc.injective).cardinal_eq]
      simp
    have le : (hankelMinor P rows columns).cRank ≤ (hankelMatrix P).cRank :=
      (hankelMatrix P).cRank_submatrix_le rows columns
    rw [hr] at le
    exact (by exact_mod_cast Nat.not_succ_le_self s : ¬ (↑(s + 1) : Cardinal) ≤ ↑s) (le.trans h)

end BDC.Cylinders
