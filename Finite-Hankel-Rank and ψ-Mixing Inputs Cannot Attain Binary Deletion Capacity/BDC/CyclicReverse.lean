import BDC.CyclicTrace
import BDC.LeftProbe

/-! Running an aligned cycle backwards, including the endpoint phase change
for words whose lengths are not multiples of the cycle length. -/
namespace BDC.CyclicGeometry.System
open BDC.Cylinders BDC.Source BDC.FiniteMixing BDC.ShiftAverage BDC.Probe BDC.Thinning
open Fin.NatCast
open scoped BigOperators
noncomputable section
variable {P : Family} (S : System P)

private def backwards {h : ℕ} [NeZero h] (q : Fin h → Family) (i : Fin h) : Family :=
  fun w => q (-i-(w.length:Fin h)) w.reverse

private theorem next_phase {h : ℕ} [NeZero h] (p : 0 < h) (i : Fin h) :
    (⟨(i.val+1)%h,Nat.mod_lt _ p⟩ : Fin h) = i+1 := by
  apply Fin.ext
  simp only [Fin.val_add,Fin.val_one',Nat.add_mod_mod]

/-- Word reversal interchanges the left and right conditional exteriors.
Its initial phase is indexed from the right endpoint of each raw window. -/
def reverse : System (reversed P) := by
  letI : NeZero S.h := ⟨S.positive.ne'⟩
  let q := backwards S.phases
  have move (i : Fin S.h) (w : Word) :
      mass (S.phases i) (false::w)+mass (S.phases i) (true::w) = mass (S.phases (i+1)) w := by
    have e := S.move i w
    rw [shift_apply,next_phase S.positive i] at e
    exact e
  refine ⟨S.h,S.positive,q,?_,?_,?_,S.G,S.divisible,S.c,S.C,S.lower_pos,S.upper_pos,?_⟩
  · intro i
    refine ⟨(S.consistent _).1,fun w => (q i w).property.1,fun w => ?_⟩
    change mass (S.phases _) w.reverse = mass (S.phases _) (w++[false]).reverse + mass (S.phases _) (w++[true]).reverse
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.length_append,
      List.length_singleton,Nat.cast_add,Nat.cast_one]
    rw [move]
    congr 2
    abel
  · intro i w
    rw [next_phase S.positive i]
    simp only [shift_apply,q,backwards,mass,List.reverse_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have eq : -i-((w.length:Fin S.h)+1) = -(i+1)-(w.length:Fin S.h) := by abel
    rw [eq]
    exact ((S.consistent _).2.2 w.reverse).symm
  · intro w
    change mass P w.reverse = (∑ i, mass (S.phases (-i-(w.length:Fin S.h))) w.reverse) / S.h
    rw [S.average]
    let e : Equiv.Perm (Fin S.h) := ⟨fun i => -i-(w.length:Fin S.h),fun i => -i-(w.length:Fin S.h),
      fun i => by simp [sub_eq_add_neg,add_comm,add_left_comm],fun i => by simp [sub_eq_add_neg,add_comm,add_left_comm]⟩
    exact congrArg (fun z : ℝ => z/S.h) (Equiv.sum_comp e (fun j => mass (S.phases j) w.reverse)).symm
  · intro i j hj dj u v du dv
    have uj : (u.length:Fin S.h) = 0 := Fin.natCast_eq_zero.mpr du
    have vj : (v.length:Fin S.h) = 0 := Fin.natCast_eq_zero.mpr dv
    have jj : (j:Fin S.h) = 0 := Fin.natCast_eq_zero.mpr dj
    have eq : joint (q i) j u v = joint (S.phases (-i)) j v.reverse u.reverse := by
      unfold joint
      simp only [q,backwards,mass,List.length_append,List.length_ofFn,Nat.cast_add,uj,jj,vj,
        add_zero,sub_zero,List.reverse_append,← List.append_assoc]
      exact sum_flip j (fun z => mass (S.phases (-i)) (v.reverse++z++u.reverse))
    rw [eq]
    have bd := S.aligned (-i) j hj dj v.reverse u.reverse (by simpa using dv) (by simpa using du)
    simp only [q,backwards,mass,uj,vj,sub_zero] at *
    simpa only [mul_right_comm _ ((S.phases _) v.reverse : ℝ) ((S.phases _) u.reverse : ℝ)] using bd

theorem reverse_h : S.reverse.h = S.h := rfl

theorem reverse_mass (i : Fin S.h) (w : Word) :
    letI : NeZero S.h := ⟨S.positive.ne'⟩
    mass (S.reverse.phases i) w = mass (S.phases (-i-(w.length:Fin S.h))) w.reverse := rfl

end
end BDC.CyclicGeometry.System
