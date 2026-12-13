import BDC.StationaryEditWindows
import BDC.CyclicVariation
import BDC.CyclicGenuine
import BDC.PhaseGridCharge
import BDC.RunCapacity

namespace BDC.CyclicFinal
open BDC.Rate BDC.Cylinders BDC.CyclicGeometry BDC.SeamBound

/-- The remaining probe obligation is about failure of a specified finite
unmarked likelihood test under the actual stationary law. -/
theorem exclusion_of_genuine
    (genuine : ∀ {d : ℝ}, 0 < d → d < 1 → ∀ {P : Family}, (S : System P) → Stationary P →
       (∀ b : Bool, 0 < mass P [b]) → 0 < rate d P → Genuine d P) :
    BDC.Claims.CyclicNonattainment := by
  intro d hd hd1 P hP cy
  by_cases hr : 0 < rate d P
  · have lets (b : Bool) : 0 < mass P [b] := by
      by_contra! h
      have z := BDC.Variational.unary_rate hd.le hd1.le P hP b (le_antisymm h (P _).property.1)
      linarith
    obtain ⟨S⟩ := system_exists P cy
    have truth := genuine hd hd1 S hP lets hr
    obtain ⟨H,hH,cuts⟩ := S.uniform_phase_seam hd hd1 hP lets truth
    obtain ⟨D,_,charge⟩ := BDC.PhaseCharge.grid_of_genuine hd hd1 S hP lets truth
    let i : Fin S.h := ⟨0,S.positive⟩
    exact BDC.CyclicVariation.exclusion hd hd1 S hP lets hH (fun j n m _ _ => cuts j n m)
      i S.G S.divisible le_rfl (D:=D) (fun n a b J hn ha hb hj hp =>
        charge i S.G n a b J le_rfl S.divisible ha hb hj hn hp)
  · exact (le_of_not_gt hr).trans_lt (BDC.RunCapacity.positive hd hd1)

/-- Use a whole number of periods on both sides. The extra two periods
also suffice for the general exterior comparison with unaligned endpoints. -/
theorem strict_of_system {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    {P : Family} (S : System P) (st : Stationary P) :
    rate d P < capacity d := by
  by_cases positive : 0 < rate d P
  · let i : Fin S.h := ⟨0,S.positive⟩
    let L := S.G + 2*S.h
    have divL : S.h ∣ L := dvd_add S.divisible (dvd_mul_left _ _)
    have large : S.G ≤ L := Nat.le_add_right _ _
    obtain ⟨J,V,θ,_,_,_,_,_,_,_,_,windows⟩ :=
      StationaryEditWindows.aligned_windows hd hd1 S st positive i L divL large
        (by norm_num : 0 < (1:ℝ)/20) (by norm_num)
    obtain ⟨n,grid,hn,split,_,_,_,stationary,improved⟩ := windows.exists
    exact improved.trans_le (rate_le_capacity hd.le hd1.le _ stationary)
  · exact (le_of_not_gt positive).trans_lt (RunCapacity.positive hd hd1)

/-- TIT Theorem 1 for a finite cyclic mixture of aligned source laws. -/
theorem cyclic_nonattainment : BDC.Claims.CyclicNonattainment := by
  intro d hd hd1 P st comparison
  obtain ⟨S⟩ := system_exists P comparison
  exact strict_of_system hd hd1 S st

end BDC.CyclicFinal
