import BDC.RankProduct
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A positive sequence of word masses with vanishing successive ratios
gives independent Hankel columns indexed by the lengths of those words. -/
namespace BDC.RunRank
open BDC.Cylinders Filter Finset Set Submodule
open scoped Topology BigOperators
noncomputable section

private theorem later_ratio (a : ℕ → ℝ) (pos : ∀ n, 0<a n)
    (ratio : Tendsto (fun n => a (n+1)/a n) atTop (𝓝 0)) (i k : ℕ) :
    Tendsto (fun n => a (n+i+k+1)/a (n+i)) atTop (𝓝 0) := by
  induction k with
  | zero =>
    simpa [Function.comp_def] using ratio.comp (tendsto_add_atTop_nat i)
  | succ k ih =>
    have next := ratio.comp (tendsto_add_atTop_nat (i+k+1))
    have times := next.mul ih
    simp only [Function.comp_def,zero_mul] at times
    convert times using 1
    funext n
    simp only [Nat.add_assoc]
    field_simp [ne_of_gt (pos _)]

/-- All finite natural ranks are strictly below the cardinal real word Hankel rank. -/
theorem rank_of_ratio (P : Family) (b : Bool)
    (pos : ∀ n, 0<mass P (List.replicate n b))
    (ratio : Tendsto (fun n => mass P (List.replicate (n+1) b)/mass P (List.replicate n b)) atTop (𝓝 0)) :
    ∀ s : ℕ, (s:Cardinal) < (hankelMatrix P).cRank := by
  classical
  let a := fun n => mass P (List.replicate n b)
  let cols := fun n => (hankelMatrix P).col (List.replicate n b)
  have ind : LinearIndependent ℝ cols := by
    refine linearIndependent_iff'.2 ?_
    intro S c zero j hj
    by_contra ne
    let T := S.filter fun k => c k ≠ 0
    have nonempty : T.Nonempty := ⟨j,mem_filter.mpr ⟨hj,ne⟩⟩
    let i := T.min' nonempty
    have imem : i∈T := T.min'_mem nonempty
    have ⟨is,ipos⟩ := mem_filter.mp imem
    have base (n : ℕ) : ∑ k∈S,c k*a (n+k)=0 := by
      have h := congrFun zero (List.replicate n b)
      simpa only [cols,Matrix.col,Matrix.transpose_apply,Matrix.of_apply,hankelMatrix,List.replicate_add,a,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h
    let val := fun k : ℕ => if k=i then c i else 0
    have term (k : ℕ) (hk : k∈S) :
        Tendsto (fun n => c k*a (n+k)/a (n+i)) atTop (𝓝 (val k)) := by
      by_cases eq : k=i
      · subst k
        simp [val,ne_of_gt (pos _),a]
      · by_cases ck : c k=0
        · simp [ck,val,eq]
        · have lo : i≤k := T.min'_le k (mem_filter.mpr ⟨hk,ck⟩)
          obtain ⟨t,kt⟩ : ∃ t, k=i+t+1 := ⟨k-i-1,by omega⟩
          simpa [val,eq,kt,Nat.add_assoc,mul_div_assoc] using (later_ratio a pos ratio i t).const_mul (c k)
    have lim := tendsto_finsetSum S term
    have sumval : ∑ k∈S,val k = c i := by simp [val,is]
    rw [sumval] at lim
    have functions : (fun n => ∑ k∈S,c k*a (n+k)/a (n+i))=(fun _ : ℕ => (0:ℝ)) := by
      funext n
      simp only [div_eq_mul_inv,←Finset.sum_mul,base,zero_mul]
    rw [functions] at lim
    exact ipos (tendsto_nhds_unique lim tendsto_const_nhds)
  have sub : span ℝ (range cols) ≤ span ℝ (range (hankelMatrix P).col) :=
    span_mono (by rintro _ ⟨k,rfl⟩; exact ⟨List.replicate k b,rfl⟩)
  have rank := Submodule.rank_mono sub
  rw [rank_span ind,←(Equiv.ofInjective _ ind.injective).cardinal_eq,Cardinal.mk_nat] at rank
  exact fun s => Cardinal.natCast_lt_aleph0.trans_le rank

end
end BDC.RunRank
