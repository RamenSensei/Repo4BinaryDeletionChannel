import BDC.RunMaskScore

/-! Splitting each count into its nonempty indicator and a positive length
does not change the law of any observed unmarked trace. -/
namespace BDC.RunMaskDistribution
open BDC.Subadditivity BDC.PositiveRunGroups BDC.AlternatingEntropy BDC.AlternatingRuns
open BDC.RunObservationEntropy BDC.RunMaskScore Finset
noncomputable section
open scoped Classical

def assemble {n B : ℕ} (a : (Fin n→Bool) × (Fin n→Fin B)) : Counts n B :=
  fun i => if a.1 i then (a.2 i).succ else 0

private theorem one {B : ℕ} (z : Fin (B+1)→ℝ) (zt : ∑ i,z i=1) (q : z 0<1) (j : Fin (B+1)) :
    (∑ b : Bool,∑ x : Fin B,if (if b then x.succ else 0)=j then weight (z 0) b*positiveLaw z x else 0) = z j := by
  induction j using Fin.cases with
  | zero => simp [Fintype.sum_bool,weight,←mul_sum,positiveLaw_total z zt q]
  | succ j =>
    have ne : (0 : Fin (B+1)) ≠ j.succ := fun h=>by have := congrArg Fin.val h;simp at this
    simp only [Fintype.sum_bool,weight,if_true,Bool.false_eq_true,if_false,Fin.succ_inj,
      ne,ite_false,sum_const_zero,add_zero]
    rw [sum_ite_eq']
    simp [positiveLaw,show 1-z 0 ≠ 0 from (sub_pos.mpr q).ne',mul_div_cancel₀]

theorem disintegrate {B n : ℕ} (z : Fin (B+1)→ℝ) (zt : ∑ i,z i=1) (q : z 0<1) :
    push (assemble (n:=n) (B:=B)) (fun a=>iid (weight (z 0)) n a.1 * iid (positiveLaw z) n a.2)=iid z n := by
  funext j
  let f (i : Fin n) (b : Bool) (x : Fin B) :=
    if (if b then x.succ else 0)=j i then weight (z 0) b * positiveLaw z x else 0
  have product (m : Fin n→Bool) (x : Fin n→Fin B) :
      (∏ i,f i (m i) (x i)) =
      (if assemble (m,x)=j then iid (weight (z 0)) n m*iid (positiveLaw z) n x else 0) := by
    simp only [f,Fintype.prod_ite_zero,prod_mul_distrib,iid,funext_iff,assemble]
  unfold push
  rw [Fintype.sum_prod_type]
  simp_rw [←product]
  calc
    _ = ∑ m : Fin n→Bool,∏ i,∑ x : Fin B,f i (m i) x :=
      sum_congr rfl fun m _ => (Fintype.prod_sum (fun i (x : Fin B)=>f i (m i) x)).symm
    _ = ∏ i,∑ b : Bool,∑ x : Fin B,f i b x :=
      (Fintype.prod_sum (fun i (b:Bool)=>∑ x : Fin B,f i b x)).symm
    _ = _ := prod_congr rfl fun i _=>one z zt q (j i)

theorem model {n B : ℕ} (z : Fin (B+1)→ℝ) (_zn : ∀ i,0≤z i) (zt : ∑ i,z i=1) (q : z 0<1) :
    obsH (iid z n) encoded =
    obsH (fun xy : (Fin n→Bool) × (Fin n→Fin B) => iid (weight (z 0)) n xy.1 * iid (positiveLaw z) n xy.2)
      (fun xy=>encoded (assemble xy)) := by
  apply of_expectations
  intro f
  rw [←disintegrate z zt q]
  exact BDC.EntropyMaps.weighted _ _ (fun x=>f (encoded x))

end
end BDC.RunMaskDistribution
