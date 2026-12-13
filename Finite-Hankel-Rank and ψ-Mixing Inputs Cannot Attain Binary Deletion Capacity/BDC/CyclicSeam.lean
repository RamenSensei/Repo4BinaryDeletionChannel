import BDC.CyclicProbe
import BDC.SeamBound

/-! The two finite cyclic exterior tests imply exponential scanning bounds and a
uniform old-cut entropy bound once the genuine unmarked probe is reliable. -/
namespace BDC.CyclicGeometry.System
open BDC.Cylinders (Stationary Family mass)
open BDC.Source BDC.Channel BDC.Information BDC.Thinning BDC.SeamBound BDC.MeanScore
noncomputable section
variable {P : Family} (S : System P)

include S in
theorem stages {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (hp : Stationary P)
    (letters : ∀ b : Bool, 0 < mass P [b]) (reliable : Genuine d P) : Stages d hd1.le P :=
  stages_of_tests hd hd1 P hp reliable
    ⟨S.stationary_left_false hd hd1 hp letters,S.stationary_false hd hd1 hp letters⟩

include S in
theorem uniform_seam {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (hp : Stationary P)
    (letters : ∀ b : Bool, 0 < mass P [b]) (reliable : Genuine d P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n m, seam d P n m ≤ B :=
  seam_of_stages hd hd1 P hp (S.stages hd hd1 hp letters reliable)

theorem phase_seam_le {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (i : Fin S.h) (n m : ℕ) :
    seam d (S.phases i) n m ≤ S.h*seam d P n m := by
  let w := fun x : Raw n × Raw m => List.ofFn x.1 ++ List.ofFn x.2
  let f := fun x : Raw n × Raw m => Localization.conditionalCutEntropy (RowSplit.seamTable d (1-d) x.1 x.2) (n+1)
  have e := S.average_linear w f
  simp only [Fintype.sum_prod_type] at e
  change seam d P n m = (∑ j, seam d (S.phases j) n m) / S.h at e
  rw [e,mul_comm (S.h:ℝ),div_mul_cancel₀ _ (show (S.h:ℝ) ≠ 0 by exact_mod_cast S.positive.ne')]
  exact Finset.single_le_sum (fun j _ => seam_nonneg hd hd1 (S.phases j) n m) (Finset.mem_univ i)

/-- The same finite bound works for every initial raw phase. -/
theorem uniform_phase_seam {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (hp : Stationary P)
    (letters : ∀ b : Bool, 0 < mass P [b]) (reliable : Genuine d P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (i : Fin S.h) n m, seam d (S.phases i) n m ≤ B := by
  obtain ⟨B,hB,h⟩ := S.uniform_seam hd hd1 hp letters reliable
  exact ⟨S.h*B,mul_nonneg (Nat.cast_nonneg _) hB,fun i n m => (S.phase_seam_le hd.le hd1.le i n m).trans
    (mul_le_mul_of_nonneg_left (h n m) (Nat.cast_nonneg _))⟩

end
end BDC.CyclicGeometry.System
