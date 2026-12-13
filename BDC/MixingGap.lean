import BDC.Paper

/-! TIT Corollary 2, its consequence for a sequence approaching capacity. -/
namespace BDC.MixingGap
open BDC.Cylinders BDC.Source BDC.Rate Filter Topology
noncomputable section

/-- Least raw gap with the specified closed relative comparison at all larger gaps. -/
def firstGap (P : Family) (hP : PsiMixing P) (η : ℝ) (hη : 0 < η) : ℕ := by
  classical
  exact Nat.find (hP η hη)

theorem firstGap_spec (P : Family) (hP : PsiMixing P) (η : ℝ) (hη : 0 < η) :
    ProductBounds P (firstGap P hP η hη) (1-η) (1+η) := by
  classical
  exact Nat.find_spec (hP η hη)

theorem firstGap_min (P : Family) (hP : PsiMixing P) (η : ℝ) (hη : 0 < η)
    (j : ℕ) (hj : ProductBounds P j (1-η) (1+η)) : firstGap P hP η hη ≤ j := by
  classical
  exact Nat.find_min' (hP η hη) hj

theorem diverges {d η : ℝ} (hd : 0 < d) (hd1 : d < 1) (hη : 0 < η) (hη1 : η < 1)
    (P : ℕ → Family) (hp : ∀ n, Stationary (P n)) (hm : ∀ n, PsiMixing (P n))
    (near : Tendsto (fun n => rate d (P n)) atTop (𝓝 (capacity d))) :
    Tendsto (fun n => firstGap (P n) (hm n) η hη) atTop atTop := by
  apply tendsto_atTop.mpr
  intro t
  obtain ⟨κ,hκ,b⟩ := Paper.common_product_gap d hd hd1 t (1-η) (1+η) (by linarith) (by linarith)
  filter_upwards [near.eventually_const_lt (show capacity d - κ < capacity d by linarith)] with n hn
  by_contra! h
  have cmp := firstGap_spec (P n) (hm n) η hη
  exact (not_le_of_gt hn) (b (P n) (hp n) (fun j hj => cmp j (h.le.trans hj)))

end
end BDC.MixingGap
