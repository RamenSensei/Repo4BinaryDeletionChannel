import BDC.BlockModel
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A minimal signed realization on the true p-bit block alphabet, built from
the finite-dimensional span of the ordinary word rows of a phase. -/
namespace BDC.BlockMinimal
open BDC.BlockProjection BDC.Information Matrix Submodule Set
open scoped BigOperators
noncomputable section

variable {p : ℕ}
private abbrev space (m : BWord p→ℝ) := span ℝ (range fun u : BWord p => fun v : BWord p => m (u++v))

private def row (m : BWord p→ℝ) (u : BWord p) : space m :=
  ⟨fun v => m (u++v),subset_span ⟨u,rfl⟩⟩

private def ahead (w : BWord p) : (BWord p→ℝ) →ₗ[ℝ] (BWord p→ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun v => w++v)

private def move (m : BWord p→ℝ) (w : BWord p) : space m →ₗ[ℝ] space m :=
  ((ahead w).comp (space m).subtype).codRestrict (space m) (by
    rintro ⟨g,hg⟩
    change ahead w g∈space m
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u,rfl⟩ := hy
      apply subset_span
      exact ⟨u++w,funext fun v => congrArg m (List.append_assoc u w v)⟩
    | zero => simp
    | add f g hf hg a b => rw [map_add];exact add_mem a b
    | smul a f hf h => rw [map_smul];exact smul_mem _ _ h)

/-- The starting hypothesis only restricts the dimension of actual rows;
the resulting model has both of the usual minimality properties. -/
theorem exists_model (m : BWord p→ℝ)
    (finite : FiniteDimensional ℝ (span ℝ (range (fun u : BWord p => fun v : BWord p => m (u++v))))) :
    ∃ r, Nonempty (Model p r m) := by
  let : FiniteDimensional ℝ (space m) := finite
  let r := Module.finrank ℝ (space m)
  let e := Module.finBasis ℝ (space m)
  let α : Fin r → ℝ := e.equivFun (row m [])
  let β : Fin r → ℝ := fun i => (e i).val []
  let A (b : Raw p) : Matrix (Fin r) (Fin r) ℝ := (LinearMap.toMatrix e e (move m [b])).transpose
  have eval (g : space m) : dotProduct (e.equivFun g) β = g.val [] := by
    have E := congrArg (fun z : space m => z.val []) (e.sum_repr g)
    simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul] at E
    exact E
  have act (w : BWord p) (g : space m) :
      vecMul (e.equivFun g) (prodWord A w) = e.equivFun (move m w g) := by
    induction w generalizing g with
    | nil =>
      have eq : move m [] g=g := by ext v;rfl
      simp [prodWord,eq]
    | cons b w ih =>
      have first : vecMul (e.equivFun g) (A b) = e.equivFun (move m [b] g) := by
        simpa [A,vecMul_transpose,r] using LinearMap.toMatrix_mulVec_repr e e (move m [b]) g
      rw [show prodWord A (b::w)=A b*prodWord A w from rfl,←vecMul_vecMul,first,ih]
      congr 1
  have obs (g : space m) (v : BWord p) :
      dotProduct (e.equivFun g) ((prodWord A v).mulVec β)=g.val v := by
    rw [dotProduct_mulVec,act,eval]
    change g.val (v++[])=g.val v;simp
  have rows (u : BWord p) : vecMul α (prodWord A u)=e.equivFun (row m u) := by
    rw [show α=e.equivFun (row m []) by rfl,act];rfl
  refine ⟨r,⟨⟨α,β,A,fun w => (obs (row m []) w).symm,?_,?_⟩⟩⟩
  · let c (v : BWord p) := (prodWord A v).mulVec β
    apply (span_flip_eq_top_iff_linearIndependent (f:=Function.swap c)).mpr
    apply Fintype.linearIndependent_iff.mpr
    intro f h i
    obtain ⟨g,rfl⟩ := e.equivFun.surjective f
    have zero : g=0 := by
      ext v
      change g.val v=0
      rw [←obs g v]
      simpa only [dotProduct,c,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.swap,Pi.zero_apply] using congrFun h v
    rw [zero,map_zero];rfl
  · intro f tests
    have span (g : BWord p→ℝ) (hg : g∈space m) : dotProduct (e.equivFun ⟨g,hg⟩) f=0 := by
      induction hg using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨u,rfl⟩ := hy
        change dotProduct (e.equivFun (row m u)) f=0
        rw [←rows,←dotProduct_mulVec];exact tests u
      | zero => change dotProduct (e.equivFun 0) f=0;rw [map_zero,zero_dotProduct]
      | add g h hg hh a b =>
        change dotProduct (e.equivFun (⟨g,hg⟩+⟨h,hh⟩)) f=0
        rw [map_add,add_dotProduct,a,b,add_zero]
      | smul a g hg h =>
        change dotProduct (e.equivFun (a • ⟨g,hg⟩)) f=0
        rw [map_smul,smul_dotProduct,h,smul_zero]
    apply dotProduct_eq_zero
    intro x
    obtain ⟨g,rfl⟩ := e.equivFun.surjective x
    exact (dotProduct_comm ..).trans (span g g.2)

end
end BDC.BlockMinimal
