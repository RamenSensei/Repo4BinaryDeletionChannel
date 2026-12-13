import BDC.Consequences
import BDC.CyclicFinal

/-! Enter the main proof with thresholds in whole intervening blocks.
The constructed system uses the manuscript's max gap, min lower bound
and max upper bound, without changing the order of the phases. -/
namespace BDC.BlockComparison
open BDC.Cylinders BDC.ShiftAverage BDC.Source BDC.Rate BDC.CyclicGeometry
noncomputable section

variable {P : Family} {p : ℕ} (hp : 0 < p) (phase : Fin p → Family)
  (one : ∀ i, OneSided (mass (phase i)))
  (move : ∀ i w, shiftOp (mass (phase i)) w =
    mass (phase ⟨(i.val+1)%p,Nat.mod_lt _ hp⟩) w)
  (avg : ∀ w, mass P w = (∑ i, mass (phase i) w) / p)
  (q : Fin p → ℕ) (c C : Fin p → ℝ)
  (hc : ∀ i, 0 < c i) (hcC : ∀ i, c i ≤ C i)
  (bound : ∀ i, ∀ j ≥ q i, ∀ u v : Word, p ∣ u.length → p ∣ v.length →
    c i * mass (phase i) u * mass (phase i) v ≤ joint (phase i) (p*j) u v ∧
    joint (phase i) (p*j) u v ≤ C i * mass (phase i) u * mass (phase i) v)

include hp one move avg hc hcC bound in
def rawSystem : System P := by
  classical
  have ne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0,hp⟩, Finset.mem_univ _⟩
  let lo := Finset.univ.inf' ne c
  let hi := Finset.univ.sup' ne C
  have lower i : lo ≤ c i := Finset.inf'_le _ (Finset.mem_univ i)
  have upper i : C i ≤ hi := Finset.le_sup' _ (Finset.mem_univ i)
  refine ⟨p,hp,phase,one,move,avg,p * Finset.univ.sup q,dvd_mul_right ..,lo,hi,
    (Finset.lt_inf'_iff _).mpr (fun i _ => hc i),
    (hc ⟨0,hp⟩).trans_le ((hcC _).trans (upper _)),?_⟩
  intro i g hg aligned u v hu hv
  have enough : p * q i ≤ g := (Nat.mul_le_mul_left p
    (Finset.le_sup (f:=q) (Finset.mem_univ i))).trans hg
  obtain ⟨a,b⟩ := SharpGain.from_block_gaps hp (bound i) g enough aligned u v hu hv
  have nn := mul_nonneg (phase i u).property.1 (phase i v).property.1
  constructor
  · rw [mul_assoc] at a ⊢
    exact (mul_le_mul_of_nonneg_right (lower i) nn).trans a
  · rw [mul_assoc] at b ⊢
    exact b.trans (mul_le_mul_of_nonneg_right (upper i) nn)

include hp one move avg hc hcC bound in
theorem nonattainment {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (st : Stationary P) :
    rate d P < Operational.operationalCapacity d := by
  rw [Paper.operational_eq_capacity hd hd1]
  exact CyclicFinal.strict_of_system hd hd1 (rawSystem hp phase one move avg q c C hc hcC bound) st

end
end BDC.BlockComparison
