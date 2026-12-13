import BDC.Rate
import BDC.Subadditivity
import Mathlib.Analysis.Subadditive
import Mathlib.Data.List.OfFn

namespace BDC.Rate
open BDC.Cylinders BDC.Source BDC.Information Set Filter
open scoped Topology
noncomputable section

/-- Left and right marginalization of the stationary cylinder law on a contiguous block. -/
theorem sum_prefix (P : Family) (h : Stationary P) (n : ℕ) (u : Word) :
    ∑ z : Raw n, mass P (List.ofFn z ++ u) = mass P u := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    rw [← e.sum_comp (fun z => mass P (List.ofFn z ++ u)), Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [e, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.cons_append]
    rw [← Finset.sum_add_distrib]
    simpa only [add_comm (mass P (true :: _)), ← h.2.1] using ih

theorem sum_suffix (P : Family) (h : Stationary P) (n : ℕ) (u : Word) :
    ∑ z : Raw n, mass P (u ++ List.ofFn z) = mass P u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    rw [← e.sum_comp (fun z => mass P (u ++ List.ofFn z)), Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [e, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    have e' := congrArg₂ (·+·) (ih (u++[true])) (ih (u++[false]))
    simpa only [List.append_assoc, List.singleton_append] using e'.trans ((add_comm ..).trans (h.2.2 u).symm)

theorem blockInfo_subadditive {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (P : Family)
    (hP : Stationary P) : Subadditive (blockInfo d P) := by
  intro n m
  have h := BDC.Subadditivity.block_append_le d (1-d) hd (sub_nonneg.mpr hd1) (by ring)
    (n := n) (m := m) (marginal P (n+m)) (marginal_nonneg P _) (marginal_total P hP _)
  change mutualInfoBits d (1-d) (marginal P (n+m)) ≤ mutualInfoBits d (1-d) (fun x : Raw n => mass P (List.ofFn x)) + mutualInfoBits d (1-d) (fun y : Raw m => mass P (List.ofFn y))
  simpa only [marginal, List.ofFn_fin_append, sum_suffix P hP, sum_prefix P hP] using h

/-- Fekete limit in TIT II, for the actual unmarked trace and stationary input. -/
theorem blockInfo_tends_rate {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (P : Family) (hP : Stationary P) :
    Tendsto (fun n : ℕ => blockInfo d P n / n) atTop (𝓝 (rate d P)) := by
  have suba := blockInfo_subadditive hd hd1 P hP
  have hb : BddBelow (range fun n : ℕ => blockInfo d P n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (mutualInfo_nonneg hd (sub_nonneg.mpr hd1)
      _ (marginal_nonneg P _) (marginal_total P hP _)) (Nat.cast_nonneg _)
  have heq : suba.lim = rate d P := by
    rw [Subadditive.lim, rate, iInf]
    congr 1
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => simp at hi
      | succ n => exact ⟨n, by simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i+1, by simp, by simp⟩
  rw [← heq]
  exact suba.tendsto_lim hb

end
end BDC.Rate
