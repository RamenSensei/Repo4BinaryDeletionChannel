import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! A stationary four-symbol series of finite real rank with infinitely
many distinct continuation supports. Its two binary reductions are the
matrix entries of each symbol and the two marked unary run counters. -/
namespace BDC.GramExample
open Finset Matrix
open scoped BigOperators
noncomputable section

abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev Letter := Fin 4

def raw : Letter → M2 := ![!![2,0;0,1],!![1,0;0,2],!![1,-1;1,-1],!![1,1;-1,-1]]

def product (w : List Letter) : M2 := (w.map raw).prod

def square (Q : M2) : ℝ := ∑ i,∑ j,(Q i j)^2

def prob (w : List Letter) : ℝ := square (product w)/(2*9^w.length)

theorem empty : prob []=1 := by norm_num [prob,product,square,Fin.sum_univ_succ,Matrix.one_apply]

theorem nonneg (w : List Letter) : 0≤prob w := by
  apply div_nonneg (sum_nonneg fun _ _=>sum_nonneg fun _ _=>sq_nonneg _) (by positivity)

private theorem right (S : M2) : ∑ a,square (S*raw a)=9*square S := by
  norm_num [square,Fin.sum_univ_succ,raw,Matrix.mul_apply]
  ring

private theorem left (S : M2) : ∑ a,square (raw a*S)=9*square S := by
  norm_num [square,Fin.sum_univ_succ,raw,Matrix.mul_apply]
  ring

theorem sum_right (w : List Letter) : ∑ a,prob (w++[a])=prob w := by
  simp only [prob,product,List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,mul_one,
    List.length_append,List.length_cons,List.length_nil,Nat.zero_add,pow_succ,←Finset.sum_div,right]
  field_simp

theorem sum_left (w : List Letter) : ∑ a,prob (a::w)=prob w := by
  simp only [prob,product,List.map_cons,List.prod_cons,List.length_cons,pow_succ,←Finset.sum_div,left]
  field_simp

private def ix : Fin 4 → Fin 2 := ![0,0,1,1]
private def iy : Fin 4 → Fin 2 := ![0,1,0,1]
def lift (Q : M2) : M4 := fun i j=>Q (ix i) (ix j)*Q (iy i) (iy j)

private theorem lift_one : lift 1=1 := by
  ext i j;fin_cases i <;> fin_cases j <;> norm_num [lift,ix,iy,Matrix.one_apply]

private theorem lift_mul (P Q : M2) : lift (P*Q)=lift P*lift Q := by
  ext i j
  simp [lift,Fin.sum_univ_succ,Matrix.mul_apply,ix,iy]
  ring

def initial : Fin 4 → ℝ := ![1/2,0,0,1/2]
def finalVector : Fin 4 → ℝ := ![1,0,0,1]
def matrix (a : Letter) := (9:ℝ)⁻¹ • lift (raw a)

private theorem prod_matrix (w : List Letter) : (w.map matrix).prod = ((9:ℝ)^w.length)⁻¹ • lift (product w) := by
  induction w with
  | nil => simp [product,lift_one]
  | cons a w ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,matrix,ih,smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ,
      _root_.mul_inv_rev,product,lift_mul]
    rw [mul_comm ((9:ℝ)^w.length)⁻¹ (9:ℝ)⁻¹]

theorem representation (w : List Letter) : prob w = dotProduct initial (((w.map matrix).prod).mulVec finalVector) := by
  rw [prod_matrix,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  have e (Z : M2) : dotProduct initial ((lift Z).mulVec finalVector)=square Z/2 := by
    norm_num [initial,finalVector,dotProduct,Matrix.mulVec,lift,ix,iy,Fin.sum_univ_succ,square]
    ring
  rw [e];unfold prob;ring

theorem finite_representation : ∃ (α β : Fin 4→ℝ) (M : Letter→M4),∀ w : List Letter,
    prob w=dotProduct α (((w.map M).prod).mulVec β) := ⟨initial,finalVector,matrix,representation⟩

def «prefix» (m : ℕ) : List Letter := 2::List.replicate m 0
def suffix (n : ℕ) : List Letter := List.replicate n 1 ++ [2]

private theorem pow_zero (m : ℕ) : raw 0 ^ m=!![(2:ℝ)^m,0;0,1] := by
  induction m with
  | zero => ext i j;fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  | succ m ih => rw [pow_succ,ih];ext i j;fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_succ,raw,pow_succ]

private theorem pow_one (n : ℕ) : raw 1 ^ n=!![1,0;0,(2:ℝ)^n] := by
  induction n with
  | zero => ext i j;fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  | succ n ih => rw [pow_succ,ih];ext i j;fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_succ,raw,pow_succ]

private theorem marked (m n : ℕ) :
    product («prefix» m++suffix n)=((2:ℝ)^m-2^n) • raw 2 := by
  simp only [product,«prefix»,suffix,List.map_append,List.map_cons,List.map_nil,List.map_replicate,List.prod_append,
    List.prod_cons,List.prod_nil,List.prod_replicate,mul_one,pow_zero,pow_one]
  rw [show raw 2=!![1,-1;1,-1] by rfl]
  ext i j;fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ] <;> ring

theorem zero_iff (m n : ℕ) : prob («prefix» m++suffix n)=0 ↔ m=n := by
  have sq (v : ℝ) : square (v • raw 2)=4*v^2 := by
    rw [show raw 2=!![1,-1;1,-1] by rfl]
    norm_num [square,Fin.sum_univ_succ];ring
  rw [prob,marked,sq,div_eq_zero_iff]
  have nz : 2*(9:ℝ)^(«prefix» m++suffix n).length≠0 := by positivity
  simp only [nz,or_false,mul_eq_zero,OfNat.ofNat_ne_zero,false_or,pow_two,mul_eq_zero,or_self,sub_eq_zero]
  exact (pow_right_injective₀ (by norm_num : (0:ℝ)<2) (by norm_num)).eq_iff

end
end BDC.GramExample
