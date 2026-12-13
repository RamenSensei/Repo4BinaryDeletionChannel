import BDC.CompactRank
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Binary cylinder laws and the normalized finite input marginals used by the channel. -/
namespace BDC.Source
open BDC.Cylinders
open scoped BigOperators
noncomputable section

def marginal (P : Family) (n : ℕ) (x : Fin n → Bool) : ℝ := mass P (List.ofFn x)

theorem marginal_nonneg (P : Family) (n : ℕ) (x : Fin n → Bool) : 0 ≤ marginal P n x :=
  (P _).property.1

theorem marginal_total (P : Family) (h : Stationary P) (n : ℕ) :
    ∑ x, marginal P n x = 1 := by
  induction n with
  | zero => simpa [marginal] using h.1
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    rw [← e.sum_comp (marginal P (n+1)), Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [marginal, e, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.sum_add_distrib]
    convert ih using 1
    apply Finset.sum_congr rfl
    intro x _
    simpa [marginal, add_comm] using (h.2.1 (List.ofFn x)).symm

/-- Word pairs separated by exactly g unconstrained raw coordinates. -/
def joint (P : Family) (g : ℕ) (u v : Word) : ℝ :=
  ∑ z : Fin g → Bool, mass P (u ++ List.ofFn z ++ v)

/-- Word-atom form of TIT (2). Events on finite windows are disjoint unions of
equal-length atoms. Zero marginal probabilities are included in both inequalities. -/
def ProductBounds (P : Family) (g : ℕ) (c C : ℝ) : Prop :=
  ∀ j ≥ g, ∀ u v, c * mass P u * mass P v ≤ joint P j u v ∧
                  joint P j u v ≤ C * mass P u * mass P v

/-- Uniform relative deviations tend to zero in the finite-cylinder formulation. -/
def PsiMixing (P : Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g, ProductBounds P g (1-ε) (1+ε)

theorem psi_one_gap (P : Family) (h : PsiMixing P) :
    ∃ g c C, 0 < c ∧ c ≤ C ∧ ProductBounds P g c C := by
  obtain ⟨g, hg⟩ := h (1/2) (by norm_num)
  exact ⟨g, _, _, by norm_num, by norm_num, hg⟩

/-- In rank one, the minor containing the empty row and column factors every word pair. -/
theorem rankOne_iff_product (P : Family) (hn : mass P [] = 1) :
    MinorsVanish 1 P ↔ ∀ u v, mass P (u ++ v) = mass P u * mass P v := by
  constructor
  · intro hm u v
    let a : Fin 2 → Word := ![[],u]
    let b : Fin 2 → Word := ![[],v]
    have h := hm a b
    rw [Matrix.det_fin_two] at h
    simpa [a,b,hankelMinor,hn,sub_eq_zero, mul_comm] using h
  · intro h a b
    rw [Matrix.det_fin_two]
    simp only [hankelMinor, Matrix.of_apply, h]
    ring

theorem rankOne_wordMass (P : Family) (hp : Stationary P) (hm : MinorsVanish 1 P)
    (w : Word) : mass P w = (w.map fun b => mass P [b]).prod := by
  induction w with
  | nil => simpa using hp.1
  | cons b w ih =>
    have h := (rankOne_iff_product P hp.1).mp hm [b] w
    simpa [ih] using h

theorem joint_rankOne (P : Family) (hp : Stationary P) (hm : MinorsVanish 1 P)
    (g : ℕ) (u v : Word) : joint P g u v = mass P u * mass P v := by
  have hp' := (rankOne_iff_product P hp.1).mp hm
  simp only [joint, hp', ← Finset.sum_mul, ← Finset.mul_sum]
  have h := marginal_total P hp g
  simp only [marginal] at h
  rw [h, mul_one]

theorem rankOne_psi (P : Family) (hp : Stationary P) (hm : MinorsVanish 1 P) : PsiMixing P := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro j _ u v
  rw [joint_rankOne P hp hm]
  have huv := mul_nonneg (P u).property.1 (P v).property.1
  change 0 ≤ mass P u * mass P v at huv
  constructor <;> nlinarith [mul_nonneg hε.le huv]

end
end BDC.Source
