import BDC.PhaseTail
import BDC.CyclicProbeMean
import BDC.CyclicSeam

namespace BDC.CyclicGeometry.System
open BDC.Cylinders (Stationary Family mass)
open BDC.Channel BDC.Information BDC.Thinning BDC.Source BDC.Rate BDC.Probe BDC.Chunk Finset
noncomputable section

/-- Genuine full-probe likelihood on the actual finite unmarked channel,
with one scale A for all phases. The mgf controls raw predictors and the
conditional mask bound controls deletion fluctuations, on the same row. -/
theorem genuine {d : ℝ} {P : Family} (S : System P) (hd : 0<d) (hd1 : d<1)
    (hP : Stationary P) (letters : ∀ b : Bool, 0<mass P [b]) (positive : 0<rate d P) :
    BDC.SeamBound.Genuine d P := by
  classical
  let Q := retained d P
  have pq := S.retained_positive hd hd1 hP letters
  obtain ⟨R,hR,eq⟩ := retainedFamily_exists hd.le hd1 P hP
  have q0 : Q [] = 1 := (eq []).symm.trans hR.1
  have cons (w) : Q (w++[false])+Q (w++[true])=Q w := by
    change retained d P _ + retained d P _ = retained d P _
    rw [← eq,← eq,← eq];exact (hR.2.2 w).symm
  obtain ⟨_,K,_,hk,qp⟩ := S.retained_product hd hd1 hP letters
  obtain ⟨A,ap,ha,hg,drift⟩ := BDC.CyclicProbeMean.choose_length S hd hd1 hP letters positive K
  let f := predictor d (1-d) Q
  let θ := Real.log K+2
  have fl (w : Word) (hw : w.length=A) : -Real.log (A+1:ℝ) ≤ f w := by
    simpa only [hw] using BDC.CyclicProbeMean.predictor_floor hd.le hd1.le Q pq q0 cons w
  obtain ⟨B,ρ,bp,rp,rl,tail⟩ := BDC.PhaseChunk.aligned_tail S hP A ha hg f _ θ fl drift
  obtain ⟨s,s0,s1,mask⟩ := genuine_probe_reliability hd (sub_pos.mpr hd1) (by ring) Q pq q0 K hk (fun y z=>(qp y z).2) A
    (a:=1) zero_lt_one
  let q := max ρ s
  refine ⟨A,B+1,q,ap,by linarith,rp.trans_le (le_max_left ..),max_lt rl s1,fun m=>?_⟩
  let err := fun w => expect d (1-d) w (fun z => @ite ℝ (Passes d (1-d) 1 Q m w z) (Classical.propDecidable _) 0 1)
  have bd (x : Raw (m*A)) : marginal P (m*A) x * err (List.ofFn x) ≤
      (if total A f m (List.ofFn x) ≤ m*θ then marginal P (m*A) x else 0)+marginal P (m*A) x*s^m := by
    let w := List.ofFn x
    let xs := pieces A m w
    have facts := pieces_spec A m w (by simp [w])
    have pp := marginal_nonneg P (m*A) x
    split_ifs with h
    · have h' : err w ≤ 1 := by
        calc
          _ ≤ expect d (1-d) w (fun _=>1) := by
            apply Channel.expect_mono d (1-d) hd.le (sub_nonneg.mpr hd1.le);intro z;split <;> norm_num
          _ = 1 := expect_const _ _ (by ring) _ _
      exact (mul_le_mul_of_nonneg_left h' pp).trans (by rw [mul_one];linarith [mul_nonneg pp (pow_nonneg s0 m)])
    · rw [piece_score] at h
      have lo : (xs.length:ℝ)*(Real.log K + 1 + 1) ≤ (xs.map f).sum := by
        rw [facts.2.1,show Real.log K+1+1=θ by dsimp [θ];ring]
        exact (lt_of_not_ge h).le
      have e := mask 1 xs (fun x hx=>(facts.2.2 _ hx).le) lo
      change expect d (1-d) xs.flatten _ ≤ s^xs.length at e
      rw [facts.1,facts.2.1] at e
      simpa only [zero_add] using mul_le_mul_of_nonneg_left e pp
  calc
    _ ≤ _ := sum_le_sum (fun x _=>bd x)
    _ ≤ B*ρ^m + s^m := by
      rw [sum_add_distrib,←sum_mul,marginal_total P hP,one_mul]
      exact add_le_add_left (tail m) _
    _ ≤ _ := by
      rw [add_mul,one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le (le_max_left ..) m) bp.le)
        (pow_le_pow_left₀ s0 (le_max_right ..) m)

end
end BDC.CyclicGeometry.System
