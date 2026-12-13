import BDC.RankProduct

/-! Bounded real coordinates for a finite-dimensional family of nonnegative functions. -/
namespace BDC.WindowCoords
open Submodule Set Matrix
open scoped BigOperators
noncomputable section

theorem coordinates {I J : Type} (H : I → J → ℝ) (p : I → ℝ) (bound : ∀ i j, |H i j| ≤ p i)
    (fin : FiniteDimensional ℝ (span ℝ (range H))) :
    ∃ (m : ℕ) (b : Fin m → I) (w : I → Fin m → ℝ) (c : Fin m → ℝ),
      (∀ k, 0 ≤ c k) ∧ (∀ i k, |w i k| ≤ c k * p i) ∧
      ∀ i j, H i j = ∑ k, H (b k) j * w i k := by
  classical
  obtain ⟨κ,b,_,spans,ind⟩ := exists_linearIndependent' ℝ H
  have h : Module.rank ℝ (span ℝ (range H)) < Cardinal.aleph0 := Module.rank_lt_aleph0 ℝ _
  rw [← spans,rank_span ind,← (Equiv.ofInjective _ ind.injective).cardinal_eq] at h
  have : Finite κ := Cardinal.lt_aleph0_iff_finite.mp h
  let := Fintype.ofFinite κ
  let ev : J → κ → ℝ := Function.swap (H ∘ b)
  have sp : span ℝ (range ev) = ⊤ := span_flip_eq_top_iff_linearIndependent.mpr ind
  have rep (i : I) : ∃ w : κ → ℝ, ∑ k, w k • H (b k) = H i := by
    apply (mem_span_range_iff_exists_fun ℝ (v := H ∘ b)).mp
    rw [spans]
    exact subset_span ⟨i,rfl⟩
  choose w hw using rep
  have pair (i : I) (j : J) : ev j ⬝ᵥ w i = H i j := by
    simpa [ev,Function.swap,dotProduct,Finset.sum_apply,mul_comm] using congrFun (hw i) j
  let bounded (a : κ → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |a ⬝ᵥ w i| ≤ C * p i
  have all (a : κ → ℝ) : bounded a := by
    have mem : a ∈ span ℝ (range ev) := sp ▸ Submodule.mem_top
    induction mem using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j,rfl⟩ := ha
      exact ⟨1,zero_le_one,fun i => by simpa [pair] using bound i j⟩
    | zero => exact ⟨0,le_rfl,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨A,hA,h⟩ := ha
      obtain ⟨B,hB,k⟩ := hb
      exact ⟨A+B,add_nonneg hA hB,fun i => by
        rw [add_dotProduct,add_mul]; exact (abs_add_le ..).trans (add_le_add (h i) (k i))⟩
    | smul a x _ hx =>
      obtain ⟨C,hC,k⟩ := hx
      exact ⟨|a| * C,mul_nonneg (abs_nonneg _) hC,fun i => by
        rw [smul_dotProduct,smul_eq_mul,abs_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_left (k i) (abs_nonneg a)⟩
  choose C hC hc using fun k : κ => all (Pi.single k 1)
  let e := (Fintype.equivFin κ).symm
  refine ⟨_,b ∘ e,fun i => w i ∘ e,C ∘ e,fun k => hC (e k),fun i k => ?_,fun i j => ?_⟩
  · simpa [single_dotProduct] using hc (e k) i
  · exact (pair i j).symm.trans (e.sum_comp (fun k => ev j k * w i k)).symm

theorem finite_flip {I J : Type} (H : I → J → ℝ) {m : ℕ} (b : Fin m → I) (w : I → Fin m → ℝ)
    (rep : ∀ i j, H i j = ∑ k, H (b k) j * w i k) :
    FiniteDimensional ℝ (span ℝ (range (Function.swap H))) := by
  let v (k : Fin m) (i : I) := w i k
  let T := span ℝ (range v)
  have : FiniteDimensional ℝ T := Module.Finite.span_of_finite ℝ (Set.finite_range v)
  have le : span ℝ (range (Function.swap H)) ≤ T := by
    apply span_le.mpr
    rintro x ⟨j,rfl⟩
    have eq : Function.swap H j = ∑ k, H (b k) j • v k := by
      funext i; simpa [Function.swap,Finset.sum_apply,v] using rep i j
    rw [eq]
    exact Submodule.sum_mem _ (fun k _ => T.smul_mem _ (subset_span ⟨_,rfl⟩))
  exact FiniteDimensional.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)

end
end BDC.WindowCoords
