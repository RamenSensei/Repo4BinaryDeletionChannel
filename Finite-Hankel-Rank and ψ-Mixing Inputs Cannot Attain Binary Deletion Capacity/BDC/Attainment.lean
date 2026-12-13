import BDC.Nonstationary

namespace BDC.Attainment
open BDC.Rate BDC.Cylinders BDC.Source BDC.ShiftAverage BDC.Information BDC.Sliding Filter
open scoped Classical Topology
noncomputable section

def first (p : ℕ→Bool) (j : ℕ) : Word := List.ofFn (fun i : Fin j => p i)
private theorem first_succ (p : ℕ→Bool) (j : ℕ) : first p (j+1) = first p j ++ [p j] := by
  rw [first,List.ofFn_succ',List.concat_eq_append];rfl

def delta (p : ℕ→Bool) (w : Word) : ℝ := if first p w.length=w then 1 else 0
theorem delta_law (p : ℕ →Bool) : OneSided (delta p) := by
  refine ⟨by simp [delta,first],fun w=>by unfold delta;split <;> norm_num,fun w=>?_⟩
  simp only [delta,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,first_succ]
  cases bit : p w.length <;> by_cases hw : first p w.length=w <;> simp [bit,hw]

def pad {n : ℕ} (x : Raw n) (j : ℕ) : Bool := if hj : j<n then x ⟨j,hj⟩ else false

theorem extend_finite {n : ℕ} (p : InputLaw n) :
    ∃ P : Family, OneSided (mass P) ∧ marginal P n = p.val := by
  let v := fun w : Word=> ∑ x, p.val x * delta (pad x) w
  have v0 (w) : 0 ≤ v w := Finset.sum_nonneg fun x _ => mul_nonneg (p.property.1 _) ((delta_law _).2.1 w)
  have v1 (w) : v w ≤ 1 := by
    calc
      _ ≤ ∑ x, p.val x := Finset.sum_le_sum fun x _=>by
        dsimp only [delta];split <;> simp [p.property.1 x]
      _ = 1 := p.property.2
  let P : Family := fun w=> ⟨v w,v0 w,v1 w⟩
  refine ⟨P,⟨?_,v0,?_⟩,?_⟩
  · change ∑ x, p.val x*delta (pad x) [] = 1
    simp only [(delta_law _).1,mul_one,p.property.2]
  · intro w
    change v w=v (w++[false])+v (w++[true])
    dsimp only [v];rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro x _
    rw [←mul_add,← (delta_law _).2.2]
  · funext x
    have e (z : Raw n) : first (pad z) n = List.ofFn z := by simp [first,pad]
    have eq (z : Raw n) : delta (pad z) (List.ofFn x) = if z=x then 1 else 0 := by
      have inj : List.ofFn z = List.ofFn x ↔ z=x := ⟨fun h=>by
        funext i;simpa using congrArg (fun l : Word => l[i.val]?) h,congrArg _⟩
      simp only [delta,List.length_ofFn,e,inj]
    change (∑ z, p.val z * delta _ (List.ofFn x))=p.val x
    simp [eq,mul_ite]

private theorem averaged_subseq (P : ℕ→Family) (hp : ∀ i,OneSided (mass (P i))) :
    ∃ Q : Family, ∃ σ : ℕ→ℕ, StrictMono σ ∧ Stationary Q ∧
      Tendsto (fun j=>averaged (σ j+1) (Nat.succ_pos _) (mass (P (σ j))) (hp _)) atTop (𝓝 Q) := by
  let F (i : ℕ) := averaged (i+1) (Nat.succ_pos _) (mass (P i)) (hp i)
  obtain ⟨Q,σ,mono,lim⟩ := CompactSpace.tendsto_subseq F
  have law (j : ℕ) : OneSided (mass (F (σ j))) := average_oneSided _ (Nat.succ_pos _) _ (hp _)
  have coord (w : Word) : Tendsto (fun j=>mass (F (σ j)) w) atTop (𝓝 (mass Q w)) :=
    (show Continuous (fun X : Family=>mass X w) from continuous_subtype_val.comp (continuous_apply w)).continuousAt.tendsto.comp lim
  refine ⟨Q,σ,mono,⟨?_,?_,?_⟩,lim⟩
  · exact tendsto_nhds_unique (coord []) (tendsto_const_nhds.congr fun j=>(law j).1.symm)
  · intro w
    have tend := (((coord (false::w)).add (coord (true::w))).sub (coord w)).abs
    have l0 : Tendsto (fun j=>1/((σ j+1:ℕ):ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp ((tendsto_add_atTop_nat 1).comp mono.tendsto_atTop)
    have h := le_of_tendsto_of_tendsto' tend l0 (fun j=>shift_defect_bound _ _ (hp _) w)
    exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))).symm
  · intro w
    exact tendsto_nhds_unique (coord w) (((coord (w++[false])).add (coord (w++[true]))).congr fun j=>((law j).2.2 w).symm)

theorem stationary_maximizer {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    ∃ Q : Family, Stationary Q ∧ rate d Q=capacity d := by
  choose p ep _ using fun n : ℕ=>block_optimum d (n+1)
  choose P hp em using fun n=>extend_finite (p n)
  obtain ⟨Q,σ,hσ,hQ,lim⟩ := averaged_subseq P hp
  refine ⟨Q,hQ,le_antisymm (rate_le_capacity hd hd1 Q hQ) ?_⟩
  apply le_ciInf;intro k
  let len := fun j=>σ j+1
  have ltend : Tendsto len atTop atTop := (tendsto_add_atTop_nat 1).comp hσ.tendsto_atTop
  have ct := (optimum_rate_tends_capacity hd hd1).comp ltend
  let m := k+1
  have err : Tendsto (fun j=> (2*m*blockCapacity d 1)/(len j:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp ltend).const_div_atTop _
  have bound := err.add (((continuous_blockInfo d m).continuousAt.tendsto.comp lim).div_const (m:ℝ))
  have sol := le_of_tendsto_of_tendsto ct bound ((ltend.eventually_ge_atTop m).mono fun j hj=>by
    have h := tiling_bound hd hd1 (P (σ j)) (hp _) (len j) m (Nat.succ_pos _) (Nat.succ_pos _) hj
    have eq : blockInfo d (P (σ j)) (len j)=blockCapacity d (len j) := by
      change mutualInfoBits d (1-d) (marginal (P (σ j)) (σ j+1))=_
      rw [em];exact (ep _).symm
    rw [eq] at h;exact h)
  simpa [m] using sol

end
end BDC.Attainment
