import BDC.IndependentBlocks

namespace BDC.IndependentBlocks
open BDC.Channel BDC.Information BDC.Rate BDC.RowSplit BDC.Subadditivity BDC.EntropyMaps Finset Filter
open scoped Classical Topology
noncomputable section

def cost (d r : ℝ) (n : ℕ) := entropy (fun k : Fin (n+1) => binMass d r n k.val)

theorem product_lower {n m : ℕ} (d r : ℝ) (hd : 0 ≤ d) (hr : 0 ≤ r) (dr : d+r=1) (p : InputLaw n) (q : InputLaw m) :
    mutualInfoBits d r p.val + mutualInfoBits d r q.val - cost d r n ≤ mutualInfoBits d r (product p q).val := by
  let L := mix d r p.val
  let R := mix d r q.val
  let J := fun u : Out n × Out m => L u.1 * R u.2
  have nn (u) : 0 ≤ J u := mul_nonneg
    (sum_nonneg (fun x _ => mul_nonneg (p.property.1 x) (row_nonneg d r hd hr _ _)))
    (sum_nonneg (fun x _ => mul_nonneg (q.property.1 x) (row_nonneg d r hd hr _ _)))
  have tot : ∑ u, J u = 1 := by simp only [J,Fintype.sum_prod_type,←mul_sum,R,mix_total _ _ q dr,mul_one,L,mix_total _ _ p dr]
  have inj : Function.Injective (fun t : Out n × Out m => (join n m t,count t)) :=
    fun {a b} h => split_injective n m (congrArg (fun z : Out (n+m) × Fin (n+1) => (z.1,z.2.val)) h)
  have vis := entropy_injective_pair J nn tot (join n m) count inj
  have joined : push (join n m) J = mix d r (product p q).val := (mix_join d r p q).symm
  have len : push count J = fun k : Fin (n+1) => binMass d r n k.val := funext (length_cost d r p q dr)
  rw [joined,len,entropy_product L R (mix_total _ _ p dr) (mix_total _ _ q dr)] at vis
  let e := Fin.appendEquiv (α:=Bool) n m
  have rowBound (x : Raw n) (z : Raw m) : rowEntropy d r (Fin.append x z) ≤ rowEntropy d r x + rowEntropy d r z := by
    unfold rowEntropy
    rw [push_row,← entropy_product _ _ (Krow_total dr x) (Krow_total dr z)]
    exact entropy_image _ (fun y => mul_nonneg (row_nonneg _ _ hd hr _ _) (row_nonneg _ _ hd hr _ _)) _
  have costs : (∑ u, (product p q).val u * rowEntropy d r u) ≤
      (∑ x,p.val x * rowEntropy d r x) + ∑ z,q.val z*rowEntropy d r z := by
    rw [← e.sum_comp]
    have eq (v : Raw n × Raw m) : (product p q).val (e v) = p.val v.1*q.val v.2 := by
      change p.val (e.symm (e v)).1*q.val (e.symm (e v)).2=_
      rw [Equiv.symm_apply_apply]
    simp only [eq,Fintype.sum_prod_type]
    calc
      _ ≤ ∑ x,∑ z, p.val x * q.val z*(rowEntropy d r x+rowEntropy d r z) :=
        sum_le_sum fun x _ => sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (rowBound x z)
          (mul_nonneg (p.property.1 _) (q.property.1 _))
      _ = _ := by
        have eq' (x : Raw n) (z : Raw m) : p.val x*q.val z*(rowEntropy d r x+rowEntropy d r z) =
            (p.val x*rowEntropy d r x)*q.val z + p.val x*(q.val z*rowEntropy d r z) := by ring
        simp only [eq',sum_add_distrib,←mul_sum,q.property.2,mul_one,←sum_mul,p.property.2,one_mul]
  simp only [info_entropy]
  change entropy L - _ + (entropy R - _) - entropy _ ≤ _
  linarith

theorem finite_block_lower {d : ℝ} (hd : 0 ≤ d) (h1 : d ≤ 1) (n : ℕ) (hn : 0 < n) :
    (blockCapacity d n-cost d (1-d) n)/n ≤ capacity d := by
  let Δ := blockCapacity d n - cost d (1-d) n
  have C0 : 0 ≤ blockCapacity d 0 := by
    obtain ⟨p,hp,_⟩ := block_optimum d 0
    rw [hp];exact mutualInfo_nonneg hd (sub_nonneg.mpr h1) p.val p.property.1 p.property.2
  have rep (k : ℕ) : k*Δ ≤ blockCapacity d (k*n) := by
    induction k with
    | zero => simpa using C0
    | succ k ih =>
      obtain ⟨p,ep,_⟩ := block_optimum d n
      obtain ⟨q,eq,_⟩ := block_optimum d (k*n)
      have b := (product_lower d (1-d) hd (sub_nonneg.mpr h1) (by ring) p q).trans (le_blockCapacity d _ (product p q))
      rw [← ep,← eq] at b
      rw [Nat.succ_mul,Nat.add_comm (k*n) n]
      dsimp [Δ] at *;push_cast;linarith
  have mtop : Tendsto (fun k : ℕ => k*n) atTop atTop := by
    exact tendsto_atTop_mono (f:=fun k : ℕ => k) (fun k => Nat.le_mul_of_pos_right _ hn) tendsto_id
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ((optimum_rate_tends_capacity hd h1).comp mtop)
  refine (eventually_gt_atTop 0).mono fun k hk => ?_
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have n' : (0:ℝ) < n := by exact_mod_cast hn
  change Δ/n ≤ blockCapacity d (k*n)/(↑(k*n):ℝ)
  rw [Nat.cast_mul,le_div_iff₀ (mul_pos hk' n')]
  simpa only [mul_left_comm (Δ/n),div_mul_cancel₀ _ n'.ne'] using rep k

end
end BDC.IndependentBlocks
