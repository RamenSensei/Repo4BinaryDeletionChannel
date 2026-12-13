import BDC.CyclicReverse

/-! TIT §IV and §V. False acceptances at finite retained offsets with the
actual cyclic law, in either exterior direction. -/
namespace BDC.CyclicGeometry.System
open BDC.Cylinders (Stationary Family mass)
open BDC.Source BDC.FiniteMixing BDC.Thinning BDC.Probe BDC.Channel BDC.Information Finset
open Fin.NatCast
noncomputable section
variable {P : Family} (S : System P)

include S in
theorem retained_positive {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (hP : Stationary P)
    (letters : ∀ b : Bool, 0 < mass P [b]) (y : Word) : 0 < retained d P y := by
  obtain ⟨l,_,hl,_,h⟩ := S.retained_product hd hd1 hP letters
  have δ : ENNReal.ofReal d < 1 := by simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd.le).mpr hd1
  have single (b : Bool) : retained d P [b] = mass P [b] := by
    unfold retained
    rw [one_letter _ δ _ (raw_left P hP) b]
    exact ENNReal.toReal_ofReal (letters b).le
  induction y with
  | nil => change 0 < (ENNReal.ofReal (mass P [])).toReal
           rw [hP.1]; norm_num
  | cons b y ih =>
    have i := (h [b] y).1
    rw [single] at i
    exact (mul_pos (mul_pos hl (letters b)) ih).trans_le i

theorem phase_false {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hP : Stationary P)
    (letters : ∀ b : Bool, 0 < mass P [b]) :
    ∃ B : ℝ, 0 < B ∧ ∀ (i : Fin S.h) u n o k m α,
      falseMass d (S.phases i) (retained d P) u n o k m α ≤ B*mass (S.phases i) u*Real.exp (-(m:ℝ)*α) := by
  classical
  obtain ⟨B,hB,ub⟩ := S.offset_control hd0 hd1 hP letters
  refine ⟨B,hB,fun i u n o k m α => ?_⟩
  let e := Real.exp (-(m:ℝ)*α)
  have e0 : 0 ≤ e := (Real.exp_pos _).le
  have inv : e*Real.exp ((m:ℝ)*α) = 1 := by dsimp [e];rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  have pos : 0 ≤ B*mass (S.phases i) u := mul_nonneg hB.le (S.nn i u)
  calc
    _ ≤ ∑ v : Raw k, (B*mass (S.phases i) u*e)*row d (1-d) u (List.ofFn v) := by
      apply sum_le_sum;intro v _
      split_ifs with h
      · have hb := mul_le_mul_of_nonneg_left h e0
        change e*(Real.exp _ * _) ≤ _ at hb
        rw [← mul_assoc,inv,one_mul] at hb
        exact (ub i u _ n o).trans ((mul_le_mul_of_nonneg_left hb pos).trans_eq (by ring))
      · exact mul_nonneg (mul_nonneg pos e0) (row_nonneg _ _ hd0.le (sub_nonneg.mpr hd1.le) _ _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (fixed_rows_le_one hd0.le (sub_nonneg.mpr hd1.le) (by ring) u k) (mul_nonneg pos e0)).trans_eq (mul_one _)

theorem average_linear {I : Type*} [Fintype I] (w : I → Word) (f : I → ℝ) :
    (∑ x, mass P (w x)*f x) = (∑ i, ∑ x, mass (S.phases i) (w x)*f x) / S.h := by
  simp_rw [S.average,div_mul_eq_mul_div,Finset.sum_mul]
  rw [← Finset.sum_div,Finset.sum_comm]

include S in
theorem stationary_false {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hp : Stationary P)
    (letters : ∀ b : Bool, 0 < mass P [b]) :
    ∃ B : ℝ, 0 < B ∧ ∀ u n o k m α,
      falseMass d P (retained d P) u n o k m α ≤ B*mass P u*Real.exp (-(m:ℝ)*α) := by
  obtain ⟨B,hb,b⟩ := S.phase_false hd0 hd1 hp letters
  refine ⟨B,hb,fun u n o k m α => ?_⟩
  rw [falseMass_eq,S.average_linear]
  simp_rw [← falseMass_eq]
  calc
    _ ≤ (∑ i, B*mass (S.phases i) u*Real.exp (-(m:ℝ)*α))/S.h :=
      div_le_div_of_nonneg_right (sum_le_sum (fun i _ => b i u n o k m α)) (Nat.cast_nonneg _)
    _ = _ := by rw [← sum_mul,← mul_sum,S.average u]; ring

include S in
theorem stationary_left_false {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hP : Stationary P)
    (letters : ∀ b : Bool, 0 < mass P [b]) :
    ∃ B : ℝ, 0 < B ∧ ∀ u n o k m α,
      (∑ x : Raw n, mass P (List.ofFn x++u) *
        expect d (1-d) (List.ofFn x) (fun z => leftFalseAt d (retained d P) u z o k m α)) ≤
        B*mass P u*Real.exp (-(m:ℝ)*α) := by
  classical
  let R := reversed P
  have l (b : Bool) : 0 < mass R [b] := by simpa [R,mass,reversed] using letters b
  obtain ⟨B,hB,h⟩ := S.reverse.stationary_false hd0 hd1 (stationary_reverse P hP) l
  refine ⟨B,hB,fun u n o k m α=> ?_⟩
  let L := fun z => leftFalseAt d (retained d P) u z o k m α
  have e (z : Word) : falseAt d (retained d R) u.reverse z o k m α = L z.reverse := by
    unfold falseAt L leftFalseAt
    simp only [List.reverse_reverse,List.length_reverse]
    let v := (z.drop o).take k
    have q : retained d R v = retained d P v.reverse := by simpa [R] using retained_reverse hd0.le hd1 P hP v.reverse
    have row : Channel.row d (1-d) u.reverse v = Channel.row d (1-d) u v.reverse := by
      simpa using row_reverse d (1-d) u v.reverse
    simp only [Passes,← show v = (z.drop o).take k from rfl,q,row]
  have ex (x : Word) : expect d (1-d) x (fun z => falseAt d (retained d R) u.reverse z o k m α) =
      expect d (1-d) x.reverse L := by
    simp only [e]
    simpa using expect_reverse d (1-d) x.reverse L
  have mEq (x : Word) : mass R (u.reverse++x) = mass P (x.reverse++u) := by simp [R,mass,reversed]
  have b := h u.reverse n o k m α
  change falseMass d R (retained d R) u.reverse n o k m α ≤ B*mass R u.reverse*Real.exp (-(m:ℝ)*α) at b
  rw [falseMass_eq] at b
  simp only [ex,mEq] at b
  rw [← sum_flip n (fun x => mass P (x++u)*expect d (1-d) x L)]
  simpa [R,mass,reversed] using b


end
end BDC.CyclicGeometry.System
