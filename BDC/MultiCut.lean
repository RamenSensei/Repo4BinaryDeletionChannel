import BDC.RowSplit

/-! TIT VI.C. Entropy price for simultaneously deleting a finite vector of old
cut labels. The estimates below involve the single-cut posteriors given only
the original observed concatenation. -/
namespace BDC.MultiCut
open BDC.Localization BDC.RowSplit BDC.Subadditivity
open scoped BigOperators
noncomputable section

private theorem weighted_push {X O : Type*} [Fintype X] [Fintype O]
    (w : X → ℝ) (obs : X → O) (f : O → ℝ) :
    ∑ o, mass w (fun x => obs x = o) * f o = ∑ x, w x * f (obs x) := by
  classical
  unfold mass
  simp only [Finset.sum_mul]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  have per (o : O) : (if obs x = o then w x else 0)*f o =
      if obs x = o then w x*f o else 0 := by split <;> simp_all
  simp only [per, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem weighted_cut {X O : Type*} [Fintype X] [Fintype O] (w : X → ℝ)
    (obs : X → O) {N : Nat} (cut : X → Fin N) :
    conditionalCutEntropy (cutJoint w obs (fun x => (cut x).val)) N * Real.log 2 =
      ∑ x, w x * (Real.log (mass w (fun z => obs z = obs x)) -
        Real.log (cutJoint w obs (fun z => (cut z).val) (obs x) (cut x).val)) := by
  classical
  let c := fun x => (cut x).val
  let J := cutJoint w obs c
  let m := fun o => mass w (fun x => obs x = o)
  have hc : ∀ x, c x < N := fun x => (cut x).isLt
  have term' (o : O) (i : Nat) :
      -(J o i) * (Real.log (J o i) - Real.log (∑ j ∈ Finset.range N, J o j)) =
        J o i * (Real.log (m o)-Real.log (J o i)) := by
    change -(J o i) * (_ - Real.log (∑ j ∈ Finset.range N, cutJoint w obs c o j)) = _
    rw [marginal_table w obs c N hc o]; dsimp [m]; ring
  unfold conditionalCutEntropy
  rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  change ∑ o, ∑ i ∈ Finset.range N, -(J o i) * (Real.log (J o i)-Real.log (∑ j ∈ Finset.range N, J o j)) = _
  simp only [term']
  exact sum_joint w obs c N hc (fun o i => Real.log (m o) - Real.log (J o i))

/-- If the visible output and all cut counts recover the realized separate
pieces, their lost joint entropy is bounded above by the sum of individual
old-cut entropies. This allows arbitrary dependence among the cuts. -/
theorem entropy_loss_le_single_cuts {X O I : Type*} [Fintype X] [Fintype O] [Fintype I]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (obs : X → O) {N : Nat} (cut : I → X → Fin N)
    (inj : Function.Injective (fun x => (obs x, fun j => cut j x))) :
    entropy w - entropy (fun o => mass w (fun x => obs x = o)) ≤
      ∑ j, conditionalCutEntropy (cutJoint w obs (fun x => (cut j x).val)) N := by
  classical
  let m := fun o => mass w (fun x => obs x = o)
  let J := fun j o k => cutJoint w obs (fun x => (cut j x).val) o k
  let F (z : O × (I → Fin N)) := m z.1 * ∏ j, (J j z.1 (z.2 j).val / m z.1)
  let code := fun x => (obs x, fun j => cut j x)
  have mn (o : O) : 0 ≤ m o := Finset.sum_nonneg fun x _ => by split <;> first | exact hw x | rfl
  have jn (j : I) (o : O) (k : Nat) : 0 ≤ J j o k := Finset.sum_nonneg fun x _ => by split <;> first | exact hw x | rfl
  have total (j : I) (o : O) : ∑ k : Fin N, J j o k.val = m o := by
    rw [Fin.sum_univ_eq_sum_range]
    exact marginal_table w obs _ N (fun x => (cut j x).isLt) o
  have fn (t : O × (I → Fin N)) : 0 ≤ F t := mul_nonneg (mn _) (Finset.prod_nonneg
    (fun j _ => div_nonneg (jn ..) (mn _)))
  have full : ∑ t, F t ≤ ∑ x, w x := by
    have row (o : O) : ∑ a : I → Fin N, F (o,a) = m o := by
      by_cases hz : m o = 0
      · simp [F,hz]
      · simp only [F,← Finset.mul_sum, ← Fintype.prod_sum (fun j (k : Fin N) => J j o k.val / m o)]
        have each (j : I) : ∑ k : Fin N, J j o k.val / m o = 1 := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, total, mul_inv_cancel₀ hz]
        simp only [each,Finset.prod_const_one,mul_one]
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl (fun o _ => row o)]
    have h := weighted_push w obs (fun _ => 1)
    simpa [m] using h.le
  have sub : ∑ x, F (code x) ≤ ∑ x, w x := by
    rw [← Finset.sum_image (f := F) inj.injOn]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => fn z)).trans full
  have lowers (x : X) (hx : 0 < w x) : 0 < m (obs x) ∧ ∀ j, 0 < J j (obs x) (cut j x).val := by
    constructor
    · apply hx.trans_le
      have hh := Finset.single_le_sum (f := fun z => if obs z = obs x then w z else 0)
        (fun z (_ : z ∈ Finset.univ) => by split <;> first | exact hw z | rfl) (Finset.mem_univ x)
      simpa [m,mass] using hh
    · intro j
      apply hx.trans_le
      let S (z : X) := obs z = obs x ∧ (cut j z).val = (cut j x).val
      have hh := Finset.single_le_sum (f := fun z => if S z then w z else 0)
        (fun z (_ : z ∈ Finset.univ) => by split <;> first | exact hw z | rfl) (Finset.mem_univ x)
      have hsum : (∑ z, if S z then w z else 0) = J j (obs x) (cut j x).val := by
        unfold J cutJoint mass
        apply Finset.sum_congr rfl
        intro z _
        by_cases h : obs z = obs x ∧ (cut j z).val = (cut j x).val <;> simp [S,h]
      rw [← hsum]
      simpa [S] using hh
  have tangent (x : X) : w x - F (code x) ≤ term (w x) (F (code x)) := by
    rcases (hw x).eq_or_lt with hz | hp
    · rw [←hz]; simp [term,fn]
    have ⟨hm,hj⟩ := lowers x hp
    have fp : 0 < F (code x) := mul_pos hm (Finset.prod_pos fun j _ => div_pos (hj j) hm)
    have h := Real.log_le_sub_one_of_pos (div_pos fp hp)
    rw [Real.log_div fp.ne' hp.ne'] at h
    have hh := mul_le_mul_of_nonneg_right h hp.le
    simp only [sub_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hh
    unfold term; linarith
  have kl : 0 ≤ ∑ x, term (w x) (F (code x)) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => tangent x)
    rw [Finset.sum_sub_distrib] at h; linarith
  have expand (x : X) : term (w x) (F (code x)) =
      w x * Real.log (w x) - w x * Real.log (m (obs x)) +
      ∑ j, w x * (Real.log (m (obs x)) - Real.log (J j (obs x) (cut j x).val)) := by
    rcases (hw x).eq_or_lt with hz | hp
    · simp [←hz,term]
    obtain ⟨hm,hj⟩ := lowers x hp
    unfold term
    change w x * (Real.log (w x) - Real.log (m (obs x) * ∏ j, (J j (obs x) (cut j x).val / m (obs x)))) = _
    rw [Real.log_mul hm.ne' (Finset.prod_ne_zero_iff.mpr (fun j _ => (div_pos (hj j) hm).ne')),
      Real.log_prod (fun j _ => (div_pos (hj j) hm).ne')]
    simp only [Real.log_div (hj _).ne' hm.ne', mul_sub, mul_add, Finset.mul_sum,
      Finset.sum_sub_distrib]
    ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib] at kl
  rw [Finset.sum_comm (f := fun x j => w x * (Real.log (m (obs x))-Real.log (J j (obs x) (cut j x).val)))] at kl
  have hcut (j : I) : ∑ x, w x * (Real.log (m (obs x))-Real.log (J j (obs x) (cut j x).val)) =
      conditionalCutEntropy (cutJoint w obs (fun x => (cut j x).val)) N * Real.log 2 :=
    (weighted_cut w obs (cut j)).symm
  simp only [hcut,← Finset.sum_mul] at kl
  have vis := weighted_push w obs (fun o => Real.log (m o))
  change (∑ o, m o * Real.log (m o)) = _ at vis
  rw [← vis] at kl
  unfold entropy
  rw [← sub_div, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  change (∑ x, Real.negMulLog (w x)) - (∑ o, Real.negMulLog (m o)) ≤ _
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  linarith

end
end BDC.MultiCut
