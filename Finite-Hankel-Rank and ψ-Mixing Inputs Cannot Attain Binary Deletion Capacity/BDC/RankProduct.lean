import BDC.HankelRank

/-! TIT §VII.A, equation (11): finite signed Hankel rank gives a uniform
    product upper bound on unseparated word cylinders. -/
namespace BDC.Cylinders

open Set Submodule Matrix
open scoped Matrix

/-- A spanning family of suffix columns can be chosen with coordinate weights
    uniformly bounded by constants times each represented suffix probability. -/
theorem finite_column_coordinates (P : Family) (hp : Stationary P) (s : Nat)
    (hs : MinorsVanish s P) :
    ∃ (n : Nat) (col : Fin n → Word) (coef : Word → Fin n → ℝ) (C : Fin n → ℝ),
      (∀ i, 0 ≤ C i) ∧ (∀ i v, |coef v i| ≤ C i * mass P v) ∧
      ∀ u v, mass P (u ++ v) = ∑ i, mass P (u ++ col i) * coef v i := by
  classical
  let H := hankelMatrix P
  obtain ⟨κ, col, _, spans, independent⟩ := exists_linearIndependent' ℝ H.col
  have rankBound : H.cRank ≤ s := (minorsVanish_iff_hankelRank_le s P).mp hs
  change Module.rank ℝ (span ℝ (range H.col)) ≤ _ at rankBound
  rw [← spans, rank_span independent, ← (Equiv.ofInjective _ independent.injective).cardinal_eq]
    at rankBound
  have : Finite κ := Cardinal.lt_aleph0_iff_finite.mp (rankBound.trans_lt Cardinal.natCast_lt_aleph0)
  let := Fintype.ofFinite κ
  let row : Word → κ → ℝ := Function.swap (H.col ∘ col)
  have rowSpans : span ℝ (range row) = ⊤ := span_flip_eq_top_iff_linearIndependent.mpr independent
  have columnCoords (v : Word) : ∃ a : κ → ℝ, ∑ i, a i • H.col (col i) = H.col v := by
    apply (mem_span_range_iff_exists_fun ℝ (v := H.col ∘ col)).mp
    rw [spans]
    exact subset_span ⟨v, rfl⟩
  choose coef repr using columnCoords
  have pair (u v : Word) : row u ⬝ᵥ coef v = mass P (u ++ v) := by
    simpa [dotProduct, row, Function.swap, Finset.sum_apply, H, hankelMatrix, mul_comm] using
      congrFun (repr v) u
  let bounded (x : κ → ℝ) : Prop :=
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v, |x ⬝ᵥ coef v| ≤ B * mass P v
  have boundAll (x : κ → ℝ) : bounded x := by
    have mem : x ∈ span ℝ (range row) := rowSpans ▸ Submodule.mem_top
    induction mem using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, rfl⟩ := hy
      exact ⟨1, zero_le_one, fun v => by
        rw [pair, abs_of_nonneg (show 0 ≤ mass P (u ++ v) from (P _).property.1), one_mul]
        exact suffix_mass_le P hp u v⟩
    | zero => exact ⟨0, le_rfl, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨A, hA, hx⟩ := hx
      obtain ⟨B, hB, hy⟩ := hy
      exact ⟨A+B, add_nonneg hA hB, fun v => by
        rw [add_dotProduct, add_mul]
        exact (abs_add_le ..).trans (add_le_add (hx v) (hy v))⟩
    | smul a x _ hx =>
      obtain ⟨A,hA,hx⟩ := hx
      exact ⟨|a| * A, mul_nonneg (abs_nonneg _) hA, fun v => by
        rw [smul_dotProduct, smul_eq_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hx v) (abs_nonneg a)⟩
  choose C hC hcoef using fun i : κ => boundAll (Pi.single i 1)
  have coefLe (i : κ) (v : Word) : |coef v i| ≤ C i * mass P v := by
    simpa [single_dotProduct] using hcoef i v
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, col ∘ e, fun v => coef v ∘ e, C ∘ e,
    fun i => hC (e i), fun i v => coefLe (e i) v, ?_⟩
  intro u v
  exact (pair u v).symm.trans (e.sum_comp (fun j => row u j * coef v j)).symm

/-- Finite real word Hankel rank controls the ratio P(uv)/(P(u)P(v)) uniformly,
    including words with zero probability via the division-free conclusion. -/
theorem finite_rank_product_upper (P : Family) (hp : Stationary P) (s : Nat)
    (hs : MinorsVanish s P) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u v, mass P (u ++ v) ≤ C * mass P u * mass P v := by
  classical
  obtain ⟨n,col,coef,C,_,coefLe,pair⟩ := finite_column_coordinates P hp s hs
  refine ⟨max 1 (∑ i, C i), le_max_left .., ?_⟩
  intro u v
  calc
    mass P (u ++ v) = ∑ i, mass P (u ++ col i) * coef v i := pair u v
    _ ≤ ∑ i, mass P u * (C i * mass P v) := by
      apply Finset.sum_le_sum
      intro i _
      have hrow : 0 ≤ mass P (u ++ col i) := (P (u ++ col i)).property.1
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hrow).trans
        (mul_le_mul (prefix_mass_le P hp u (col i)) (coefLe i v) (abs_nonneg _) (P u).property.1)
    _ = (∑ i, C i) * mass P u * mass P v := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (P u).property.1) (P v).property.1

end BDC.Cylinders
