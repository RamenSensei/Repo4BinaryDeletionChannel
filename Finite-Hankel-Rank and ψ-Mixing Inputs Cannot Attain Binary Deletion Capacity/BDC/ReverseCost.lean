import BDC.LeftProbe
import BDC.IntervalEntropy

namespace BDC.ReverseCost
open BDC.Channel BDC.Information BDC.Source BDC.Rate BDC.IntervalEntropy BDC.RawGrid BDC.Probe BDC.FiniteMixing
open BDC.Cylinders (Stationary Family mass)
noncomputable section

theorem H_reverse (d r : ℝ) (u : Word) : H d r u.reverse = H d r u := by
  unfold H rowScore
  have eq (z : Word) : row d r u.reverse z = row d r u z.reverse := by simpa using row_reverse d r u z.reverse
  simp only [eq]
  rw [expect_reverse d r u (fun z=>bits (row d r u z)-bits 1)]

theorem cost_reverse (d : ℝ) (w : Word) (a : ℕ) (ha : a ≤ w.length) :
    cutCost d w a = cutCost d w.reverse (w.length-a) := by
  let u := w.take a
  let v := w.drop a
  have eq : u++v=w := List.take_append_drop a w
  have l : u.length=a := by simp [u,ha]
  have lr : v.reverse.length=w.length-a := by simp [v]
  have e := cut_eq (d:=d) u v
  have er := cut_eq (d:=d) v.reverse u.reverse
  rw [eq,l] at e
  rw [← List.reverse_append,eq,lr,H_reverse,H_reverse,H_reverse] at er
  rw [e,er,add_comm]

theorem output_reverse (d r : ℝ) (P : Family) (n : ℕ) (y : Word) :
    outputMass d r (marginal (reversed P) n) y.reverse = outputMass d r (marginal P n) y := by
  unfold outputMass
  have eq (w : Word) : row d r w y.reverse = row d r w.reverse y := by simpa using row_reverse d r w.reverse y
  simp only [marginal,reversed,mass,eq]
  exact sum_flip n (fun w=>mass P w*row d r w y)

theorem block_reverse (d : ℝ) (P : Family) (n : ℕ) : blockInfo d (reversed P) n = blockInfo d P n := by
  unfold blockInfo
  simp only [mutualInfoBits_eq_expectedLogRatio,expectedLogRatio]
  let r := 1-d
  let F := fun w : Word => expect d r w (fun z=> bits (row d r w z)-bits (outputMass d r (marginal P n) z))
  have per (w : Word) : expect d r w (fun z => bits (row d r w z)-bits (outputMass d r (marginal (reversed P) n) z)) =
      F w.reverse := by
    have rr (z : Word) : row d r w z = row d r w.reverse z.reverse := (row_reverse d r w z).symm
    have mm (z : Word) : outputMass d r (marginal (reversed P) n) z = outputMass d r (marginal P n) z.reverse := by
      simpa using output_reverse d r P n z.reverse
    conv_lhs => arg 4; intro z; rw [rr z,mm z]
    simpa [F] using expect_reverse d r w.reverse (fun z=> bits (row d r w.reverse z)-bits (outputMass d r (marginal P n) z))
  change (∑ x : Raw n, mass P (List.ofFn x).reverse * expect d r (List.ofFn x) _) = ∑ x : Raw n,mass P (List.ofFn x)*F (List.ofFn x)
  calc
    _ = ∑ x : Raw n, mass P (List.ofFn x).reverse * F (List.ofFn x).reverse :=
      Finset.sum_congr rfl fun x _ => congrArg (mass P (List.ofFn x).reverse * ·) (per (List.ofFn x))
    _ = _ := sum_flip n (fun w=>mass P w*F w)

theorem rate_reverse (d : ℝ) (P : Family) : rate d (reversed P) = rate d P := by
  simp only [rate,block_reverse]

end
end BDC.ReverseCost
