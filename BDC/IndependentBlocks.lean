import BDC.EntropyMaps
import Mathlib.Algebra.BigOperators.Field
import BDC.Capacity
import BDC.BinomialEntropy

namespace BDC.IndependentBlocks
open BDC.Channel BDC.Information BDC.Rate BDC.RowSplit BDC.Subadditivity BDC.EntropyMaps Finset
noncomputable section
open scoped Classical

def mix {n : ℕ} (d r : ℝ) (p : Raw n → ℝ) (y : Out n) := outputMass d r p (word n y)

theorem mix_total {n : ℕ} (d r : ℝ) (p : InputLaw n) (dr : d+r=1) :
    ∑ y, mix d r p.val y = 1 := by
  unfold mix outputMass
  rw [sum_comm]
  simp only [← mul_sum]
  change ∑ x, p.val x * ∑ y, Krow d r x y = 1
  simp only [Krow_total dr,mul_one,p.property.2]

theorem info_entropy {n : ℕ} (d r : ℝ) (p : Raw n → ℝ) :
    mutualInfoBits d r p = entropy (mix d r p) - ∑ x, p x*rowEntropy d r x := by
  unfold mutualInfoBits
  rw [← sum_out]
  simp only [sub_div,sum_sub_distrib,← sum_div,entropy,mix,rowEntropy,Krow]
  congr 1
  simp only [mul_div_assoc',mul_sum]
  rw [sum_comm,← sum_div]

def product {n m : ℕ} (p : InputLaw n) (q : InputLaw m) : InputLaw (n+m) :=
  let e := Fin.appendEquiv (α:=Bool) n m
  ⟨fun z => p.val (e.symm z).1*q.val (e.symm z).2,
    fun x => mul_nonneg (p.property.1 _) (q.property.1 _), by
      rw [← e.sum_comp];simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,←mul_sum,q.property.2,mul_one,p.property.2]⟩

theorem mix_join {n m : ℕ} (d r : ℝ) (p : InputLaw n) (q : InputLaw m) :
    mix d r (product p q).val =
      push (join n m) (fun u : Out n × Out m => mix d r p.val u.1*mix d r q.val u.2) := by
  funext y
  let e := Fin.appendEquiv (α:=Bool) n m
  have pair (v : Raw n × Raw m) : Krow d r (e v) y =
      push (join n m) (fun u : Out n × Out m => Krow d r v.1 u.1*Krow d r v.2 u.2) y :=
    congrFun (push_row d r v.1 v.2) y
  change (∑ z, (product p q).val z*Krow d r z y) = _
  rw [← e.sum_comp]
  have prod (v : Raw n × Raw m) : (product p q).val (e v) = p.val v.1*q.val v.2 := by
    change p.val (e.symm (e v)).1*q.val (e.symm (e v)).2=_
    rw [Equiv.symm_apply_apply]
  simp only [prod,pair,push,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro z _
  by_cases h : join n m z=y
  · simp only [h,if_true,mix,outputMass,Krow,Fintype.sum_prod_type,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro a _
    apply sum_congr rfl;intro b _;ring
  · simp [h]

def count {n m : ℕ} (u : Out n × Out m) : Fin (n+1) :=
  ⟨leftCount u,Nat.lt_succ_of_le (word_len n _)⟩

theorem length_cost {n m : ℕ} (d r : ℝ) (p : InputLaw n) (q : InputLaw m) (dr : d+r=1)
    (k : Fin (n+1)) :
    push (count (n:=n) (m:=m)) (fun u => mix d r p.val u.1*mix d r q.val u.2) k =
      binMass d r n k.val := by
  unfold push
  rw [Fintype.sum_prod_type]
  have spread (a : Out n) : (∑ b : Out m, if count (a,b) = k then mix d r p.val a*mix d r q.val b else 0) =
      mix d r p.val a*(if (word n a).length=k.val then 1 else 0) := by
    by_cases h : (word n a).length=k.val
    · simp [count,leftCount,h,Fin.ext_iff,← mul_sum,mix_total _ _ q dr]
    · simp [count,leftCount,h,Fin.ext_iff]
  simp only [spread]
  simp only [mix,outputMass,sum_mul]
  rw [sum_comm]
  have one (x : Raw n) : (∑ u : Out n, p.val x*row d r (List.ofFn x) (word n u)*
      (if (word n u).length=k.val then 1 else 0)) = p.val x*binMass d r n k.val := by
    simp only [mul_assoc,←mul_sum]
    congr 1
    rw [sum_out n (fun v => row d r (List.ofFn x) v*(if v.length=k.val then 1 else 0))]
    simpa only [List.length_ofFn] using row_length_mass d r (List.ofFn x) k.val
  simp only [one,←sum_mul,p.property.2,one_mul]

end
end BDC.IndependentBlocks
