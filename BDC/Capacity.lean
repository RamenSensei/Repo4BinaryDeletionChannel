import BDC.BlockLimit
import Mathlib.Analysis.Convex.StdSimplex

namespace BDC.Rate
open BDC.Cylinders BDC.Source BDC.Information Set Filter
open scoped Topology
noncomputable section

theorem block_optimum (d : ℝ) (n : ℕ) :
    ∃ p : InputLaw n, blockCapacity d n = mutualInfoBits d (1-d) p.val ∧
      ∀ q : InputLaw n, mutualInfoBits d (1-d) q.val ≤ mutualInfoBits d (1-d) p.val := by
  let S := stdSimplex ℝ (Raw n)
  have ne : S.Nonempty := ⟨_, single_mem_stdSimplex ℝ (fun _ => false : Raw n)⟩
  let f := fun p : Raw n → ℝ => mutualInfoBits d (1-d) p
  obtain ⟨p,hp,hm⟩ := (isCompact_stdSimplex ℝ (Raw n)).exists_isMaxOn ne
    (continuous_mutualInfoBits d (1-d) n).continuousOn
  let p' : InputLaw n := ⟨p,hp⟩
  let : Nonempty (InputLaw n) := ⟨p'⟩
  have max' (q : InputLaw n) : f q.val ≤ f p := isMaxOn_iff.mp hm q.val q.property
  refine ⟨p', le_antisymm (ciSup_le max') ?_, max'⟩
  exact le_ciSup (f := fun q : InputLaw n => f q.val)
    ⟨f p, fun _ ⟨q,hq⟩ => hq ▸ max' q⟩ p'

theorem le_blockCapacity (d : ℝ) (n : ℕ) (p : InputLaw n) :
    mutualInfoBits d (1-d) p.val ≤ blockCapacity d n := by
  obtain ⟨q,hq,hm⟩ := block_optimum d n
  exact (hm p).trans_eq hq.symm

theorem capacity_subadditive {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    Subadditive (blockCapacity d) := by
  intro n m
  obtain ⟨p,hp,_⟩ := block_optimum d (n+m)
  rw [hp]
  let left (x : Raw n) := ∑ y : Raw m, p.val (Fin.append x y)
  let right (y : Raw m) := ∑ x : Raw n, p.val (Fin.append x y)
  have tot : ∑ x, left x = 1 := by
    change (∑ x : Raw n, ∑ y : Raw m, p.val (Fin.append x y)) = 1
    rw [← Fintype.sum_prod_type']
    exact ((Fin.appendEquiv n m).sum_comp p.val).trans p.property.2
  have tot' : ∑ y, right y = 1 := Finset.sum_comm.trans tot
  let l : InputLaw n := ⟨left, fun _ => Finset.sum_nonneg fun _ _ => p.property.1 _, tot⟩
  let r : InputLaw m := ⟨right, fun _ => Finset.sum_nonneg fun _ _ => p.property.1 _, tot'⟩
  exact (BDC.Subadditivity.block_append_le d (1-d) hd (sub_nonneg.mpr hd1) (by ring)
    p.val p.property.1 p.property.2).trans (add_le_add (le_blockCapacity d n l) (le_blockCapacity d m r))

theorem optimum_rate_tends_capacity {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    Tendsto (fun n : ℕ => blockCapacity d n / n) atTop (𝓝 (capacity d)) := by
  have h := capacity_subadditive hd hd1
  have hb : BddBelow (range fun n : ℕ => blockCapacity d n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    obtain ⟨p,hp,_⟩ := block_optimum d n
    change 0 ≤ blockCapacity d n / n
    rw [hp]
    exact div_nonneg (mutualInfo_nonneg hd (sub_nonneg.mpr hd1) p.val p.property.1 p.property.2)
      (Nat.cast_nonneg _)
  have ht := h.tendsto_lim hb
  have hs : Tendsto (fun n : ℕ => blockCapacity d (n+1) / (n+1 : ℝ)) atTop (𝓝 h.lim) := by
    simpa [Function.comp_def] using ht.comp (tendsto_add_atTop_nat 1)
  simpa only [capacity,hs.limsup_eq] using ht

theorem rate_le_capacity {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (P : Family) (hP : Stationary P) :
    rate d P ≤ capacity d := by
  apply le_of_tendsto_of_tendsto' (blockInfo_tends_rate hd hd1 P hP) (optimum_rate_tends_capacity hd hd1)
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact le_blockCapacity d n ⟨marginal P n, marginal_nonneg P n, marginal_total P hP n⟩

end
end BDC.Rate
