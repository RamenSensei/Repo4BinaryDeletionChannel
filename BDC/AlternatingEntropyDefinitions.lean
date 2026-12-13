import BDC.AlternatingRuns

namespace BDC.AlternatingEntropy
open BDC.Subadditivity BDC.RowSplit
noncomputable section

def positiveLaw {B : ℕ} (z : Fin (B+1) → ℝ) (i : Fin B) : ℝ := z i.succ/(1-z 0)
def H1 {B : ℕ} (z : Fin (B+1) → ℝ) := entropy (positiveLaw z)
def sumIndex {B : ℕ} (ij : Fin B × Fin B) : Fin (2*B+1) := ⟨ij.1.val+1+(ij.2.val+1),by omega⟩
def H2 {B : ℕ} (z : Fin (B+1) → ℝ) := entropy (push sumIndex (fun ij => positiveLaw z ij.1*positiveLaw z ij.2))

theorem positiveLaw_nn {B : ℕ} (z : Fin (B+1) → ℝ) (zn : ∀ i,0≤z i) (q : z 0 < 1) (i : Fin B) :
    0≤positiveLaw z i := div_nonneg (zn _) (sub_pos.mpr q).le

theorem positiveLaw_total {B : ℕ} (z : Fin (B+1) → ℝ) (zt : ∑ i,z i=1) (q : z 0 < 1) :
    ∑ i,positiveLaw z i=1 := by
  rw [Fin.sum_univ_succ] at zt
  simp only [positiveLaw,div_eq_mul_inv,←Finset.sum_mul];rw [←div_eq_mul_inv];apply (div_eq_iff (sub_pos.mpr q).ne').mpr;linarith

end
end BDC.AlternatingEntropy
