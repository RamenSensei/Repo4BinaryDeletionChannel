import BDC.Corrections
import BDC.CyclicFinal
import BDC.ResetRate

/-! Stationary improvement by the manuscript's actual edited input blocks. -/
namespace BDC.StationaryEdit
open BDC.Channel BDC.Information BDC.Rate BDC.CyclicGeometry BDC.CyclicVariation
open BDC.Cylinders (Stationary Family mass)
open BDC.IndependentBlocks BDC.Corrections Filter
noncomputable section

/-- After a single choice of phase, supported equal-length cores and propensity,
every sufficiently long grid gives a strictly better stationary source when its
edited blocks are concatenated independently and the block phase is randomized. -/
theorem improved_by_edits {d : ℝ} (hd : 0 < d) (hd1 : d < 1) {P : Family}
    (S : System P) (hP : Stationary P) (positive : 0 < rate d P) (i : Fin S.h) {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    ∃ (J V : Word) (θ : ℝ), J.length = V.length ∧ J ≠ V ∧
      0 < mass (S.phases i) J ∧ 0 < mass (S.phases i) V ∧ 0 < θ ∧ θ < 1 ∧
      θ = ε * min 1 (mass (S.phases i) V / mass (S.phases i) J) ∧
      ∀ᶠ k : ℕ in atTop, let n := k * (J.length + 2*S.G)
        ∃ (p : InputLaw n) (hn : 0 < n), p.val = editedWeights (S.phases i) k S.G J V θ ∧
          n * rate d P + cost d (1-d) n < mutualInfoBits d (1-d) p.val ∧
          Stationary (blockStationary p hn) ∧ rate d P < rate d (blockStationary p hn) := by
  have letters (b : Bool) : 0 < mass P [b] := by
    by_contra! h
    have zero := BDC.Variational.unary_rate hd.le hd1.le P hP b
      (le_antisymm h (P _).property.1)
    linarith
  have truth := S.genuine hd hd1 hP letters positive
  obtain ⟨H,hH,seams⟩ := S.uniform_phase_seam hd hd1 hP letters truth
  obtain ⟨D,_,charge⟩ := BDC.PhaseCharge.grid_of_genuine hd hd1 S hP letters truth
  obtain ⟨J,V,θ,inc,B,len,ne,pJ,pV,hθ,hθ',choice,hw,hi,gain⟩ :=
    positive_density_edits hd hd1 S hP letters he he1 hH (fun j n m _ _ => seams j n m)
      i S.G S.divisible le_rfl (D:=D) (fun n a b J hn ha hb hj hp =>
        charge i S.G n a b J le_rfl S.divisible ha hb hj hn hp)
  refine ⟨J,V,θ,len,ne,pJ,pV,hθ,hθ',choice,?_⟩
  let w := J.length + 2*S.G
  have wp : 0 < (w:ℝ) := Nat.cast_pos.mpr hw
  obtain ⟨K,_,lengthBound⟩ := BDC.ResetRate.cost_linear hd.le hd1.le
    (div_pos (half_pos hi) wp)
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt ((K+B)/(inc/2))
  filter_upwards [eventually_ge_atTop k₀, eventually_gt_atTop (0:ℕ)] with k hk hkpos
  have npos : 0 < k*w := Nat.mul_pos hkpos hw
  obtain ⟨nn,total,bound⟩ := gain k
  let p : InputLaw (k*w) := ⟨editedWeights (S.phases i) k S.G J V θ,nn,total⟩
  have cutoff : K+B < k*(inc/2) := (div_lt_iff₀ (half_pos hi)).mp
    (hk₀.trans_le (by exact_mod_cast hk))
  have costBound := lengthBound (k*w)
  rw [Nat.cast_mul, show inc/2/w*((k:ℝ)*w)=(k:ℝ)*(inc/2) by field_simp] at costBound
  have paid : (k*w:ℕ)*rate d P + cost d (1-d) (k*w) < mutualInfoBits d (1-d) p.val := by
    change (k*w:ℕ)*rate d P + (k:ℝ)*inc-B ≤ mutualInfoBits d (1-d) p.val at bound
    linarith only [bound,cutoff,costBound]
  exact ⟨p,npos,rfl,paid,strict_stationary_improvement hd.le hd1.le p npos P paid⟩

end
end BDC.StationaryEdit
