import BDC.OffsetLaw

namespace BDC.Probe
open BDC.Thinning BDC.Source BDC.Channel BDC.Information Finset
open BDC.Cylinders (Stationary Family mass)
noncomputable section

private theorem dot_sum {ι : Type*} [Fintype ι] (d r : ℝ) (x : Word) (f : ι → Word → ℝ) :
    expect d r x (fun y => ∑ i, f i y) = ∑ i, expect d r x (f i) := by
  induction x generalizing f with
  | nil => rfl
  | cons a x ih =>
    simp only [Channel.expect,ih,← mul_sum, sum_add_distrib]

private theorem raw_unique {k : ℕ} (u v : Raw k) (h : List.ofFn u = List.ofFn v) : u=v := by
  funext i; simpa using congrArg (fun z : Word => z[i.val]?) h

theorem fixed_rows_le_one {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (dr : d+r=1) (u : Word) (k : ℕ) :
    (∑ v : Raw k, row d r u (List.ofFn v)) ≤ 1 := by
  classical
  unfold row; rw [← dot_sum]
  apply (expect_mono d r hd hr u _ (fun _ => 1) _).trans_eq (expect_const _ _ dr _ _)
  intro z
  by_cases h : ∃ v : Raw k, z = List.ofFn v
  · obtain ⟨v,rfl⟩ := h
    simp [show ∀ x : Raw k, List.ofFn v = List.ofFn x ↔ v=x from fun x => ⟨raw_unique v x,congrArg _⟩]
  · simp [not_exists.mp h]

/-- Joint probability of raw probe u and acceptance on a finite right exterior
at a fixed retained offset. The candidate must be present in full. -/
def falseMass (d : ℝ) (P : Family) (Q : Word → ℝ) (u : Word) (n o k m : ℕ) (α : ℝ) :=
  ∑ v : Raw k, @ite ℝ (Passes d (1-d) α Q m u (List.ofFn v)) (Classical.propDecidable _)
    (offsetMass d P u n o (List.ofFn v)) 0

def falseAt (d : ℝ) (Q : Word → ℝ) (u z : Word) (o k m : ℕ) (α : ℝ) : ℝ :=
  @ite ℝ (o+k ≤ z.length ∧ Passes d (1-d) α Q m u ((z.drop o).take k)) (Classical.propDecidable _) 1 0

private theorem falseAt_eq (d : ℝ) (Q : Word → ℝ) (u z : Word) (o k m : ℕ) (α : ℝ) :
    falseAt d Q u z o k m α = ∑ v : Raw k, @ite ℝ (Passes d (1-d) α Q m u (List.ofFn v))
      (Classical.propDecidable _) (markedAt o (List.ofFn v) z) 0 := by
  classical
  by_cases h : o+k ≤ z.length
  · let w := (z.drop o).take k
    have hw : w.length = k := by dsimp [w]; simp; omega
    let x : Raw k := fun i => w.get (i.cast hw.symm)
    have hx : List.ofFn x = w := by apply List.ext_getElem <;> simp [x,hw]
    rw [sum_eq_single x]
    · simp [falseAt,h,hx,w,markedAt,hw,show o ≤ z.length by omega,List.length_take,List.length_drop,
          show min k (z.length-o) = k by omega]
    · intro v _ hv
      have ne : w ≠ List.ofFn v := fun eq => hv (raw_unique v x (eq.symm.trans hx.symm))
      simp [markedAt,show (z.drop o).take k ≠ List.ofFn v from ne]
    · simp
  · have ne (v : Raw k) (ho : o ≤ z.length) : (z.drop o).take k ≠ List.ofFn v := by
      intro eq; have e := congrArg List.length eq; simp only [List.length_take,List.length_drop,List.length_ofFn] at e;omega
    simp [falseAt,h,markedAt,fun v => show ¬ (o ≤ z.length ∧ (z.drop o).take k = List.ofFn (v : Raw k)) from
      fun t => ne v t.1 t.2]

theorem falseMass_eq (d : ℝ) (P : Family) (Q : Word → ℝ) (u : Word) (n o k m : ℕ) (α : ℝ) :
    falseMass d P Q u n o k m α =
      ∑ x : Raw n, mass P (u++List.ofFn x)*expect d (1-d) (List.ofFn x) (fun z => falseAt d Q u z o k m α) := by
  classical
  simp only [falseAt_eq,dot_sum,mul_sum]
  rw [sum_comm]
  unfold falseMass
  apply sum_congr rfl; intro v _
  by_cases h : Passes d (1-d) α Q m u (List.ofFn v) <;> simp [h,offsetMass,expect_zero]

theorem fixed_false_test {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (P : Family) (hP : Stationary P) (g : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (bounds : ProductBounds P g c C) (letters : ∀ b : Bool, 0 < mass P [b]) :
    ∃ B : ℝ, 0 < B ∧ ∀ u n o k m α,
      falseMass d P (retained d P) u n o k m α ≤ B*mass P u*Real.exp (-(m:ℝ)*α) := by
  classical
  obtain ⟨B,hB,ub⟩ := real_offset_domination hd0 hd1 P hP g hc hC bounds letters
  refine ⟨B,hB,fun u n o k m α => ?_⟩
  let e := Real.exp (-(m:ℝ)*α)
  have e0 : 0 ≤ e := (Real.exp_pos _).le
  have inv : e*Real.exp ((m:ℝ)*α) = 1 := by dsimp [e];rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  have pos : 0 ≤ B*mass P u := mul_nonneg hB.le (P u).property.1
  calc
    _ ≤ ∑ v : Raw k, (B*mass P u*e)*row d (1-d) u (List.ofFn v) := by
      apply sum_le_sum;intro v _
      split_ifs with h
      · have hb := mul_le_mul_of_nonneg_left h e0
        change e*(Real.exp _ * _) ≤ _ at hb
        rw [← mul_assoc,inv,one_mul] at hb
        exact (ub u _ n o).trans ((mul_le_mul_of_nonneg_left hb pos).trans_eq (by ring))
      · exact mul_nonneg (mul_nonneg pos e0) (row_nonneg _ _ hd0.le (sub_nonneg.mpr hd1.le) _ _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (fixed_rows_le_one hd0.le (sub_nonneg.mpr hd1.le) (by ring) u k) (mul_nonneg pos e0)).trans_eq (mul_one _)

end
end BDC.Probe
