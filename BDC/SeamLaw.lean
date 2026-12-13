import BDC.MaskWindow
import BDC.MeanScore

/-! Exact bridge from the masked experiment to the old-row entropy charged in TIT (8). -/
namespace BDC.SeamLaw
open BDC.Channel BDC.Information BDC.Localization BDC.MaskWindow BDC.Subadditivity BDC.RowSplit
open BDC.Cylinders (Stationary Family)
open BDC.Source
open Classical

noncomputable def observe (n : Nat) (z : Raw n × Raw n) : Raw n × Out n :=
  (z.1,encode n (trace (sites z.1 z.2)))

theorem observe_word (n : Nat) (z : Raw n × Raw n) : word n (observe n z).2 = trace (sites z.1 z.2) :=
  word_encode _ _ ((trace_length _).trans_eq List.length_ofFn)

private theorem row_dot {n : Nat} (d r : ℝ) (x : Raw n) (f : Word → ℝ) :
    maskAvg d r x (fun s => f (trace s)) = ∑ y : Out n, Krow d r x y * f (word n y) := by
  unfold maskAvg Krow
  rw [mask_dot d r x f, sum_out n (fun y => row d r (List.ofFn x) y * f y)]
  have eq := sum_row_mul d r (List.ofFn x) f
  simpa only [List.length_ofFn] using eq.symm

private theorem fixed_row {n m : Nat} (d r : ℝ) (x : Raw n) (v : Raw m) (y : Out (n+m)) (i : Nat) :
    maskAvg d r (Fin.append x v) (fun s => if encode (n+m) (trace s) = y ∧ cnt s n = i then 1 else 0) =
      seamTable d r x v y i := by
  classical
  rw [maskAvg_append]
  let F (a b : Word) : ℝ := if encode (n+m) (a++b)=y ∧ a.length=i then 1 else 0
  have two (u : Raw n) : maskAvg d r v (fun s =>
      if encode (n+m) (trace (sites x u++s)) = y ∧ cnt (sites x u++s) n=i then 1 else 0) =
      ∑ b : Out m, Krow d r v b * F (trace (sites x u)) (word m b) := by
    have eq (s : Sites) : cnt (sites x u++s) n=(trace (sites x u)).length := by
      unfold cnt; have e : (sites x u).length=n := List.length_ofFn
      conv_lhs => arg 1; arg 1; arg 1; rw [← e]
      simp
    simp only [eq,trace_append]
    exact row_dot d r v (F (trace (sites x u)))
  change (∑ u : Raw n, maskWeight d r u * maskAvg d r v (fun s =>
    if encode (n+m) (trace (sites x u++s))=y ∧ cnt (sites x u++s) n=i then 1 else 0)) = _
  simp only [two]
  change maskAvg d r x (fun s => ∑ b : Out m, Krow d r v b * F (trace s) (word m b)) = _
  rw [row_dot d r x (fun a => ∑ b : Out m, Krow d r v b * F a (word m b))]
  unfold seamTable cutJoint mass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  dsimp [F,join,leftCount]; split <;> simp [*]

theorem table_for_word {n m : Nat} (d r : ℝ) (π : Raw (n+m) → ℝ)
    (x : Raw n) (v : Raw m) (y : Out (n+m)) (i : Nat) :
    cutJoint (maskLaw π d r) (observe (n+m)) (fun z => cnt (sites z.1 z.2) n)
      (Fin.append x v,y) i = π (Fin.append x v) * seamTable d r x v y i := by
  classical
  rw [← fixed_row]
  unfold cutJoint mass
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.append x v)]
  · unfold maskAvg
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    dsimp [observe,maskLaw]
    simp only [Prod.mk.injEq,true_and]
    split <;> simp [*]
  · intro j _ hj
    apply Finset.sum_eq_zero; intro b _
    simp [observe,hj]
  · simp

theorem raw_mixture (d r : ℝ) (hd : 0 ≤ d) (hr : 0 ≤ r) (n m : Nat)
    (π : Raw (n+m) → ℝ) (hπ : ∀ x, 0 ≤ π x) :
    conditionalCutEntropy (cutJoint (maskLaw π d r) (observe (n+m)) (fun z => cnt (sites z.1 z.2) n)) (n+1)
      = ∑ x : Raw n, ∑ v : Raw m, π (Fin.append x v) * conditionalCutEntropy (seamTable d r x v) (n+1) := by
  let e := Fin.appendEquiv n m (α:=Bool)
  let q (x : Raw (n+m)) := seamTable d r (e.symm x).1 (e.symm x).2
  have tab : cutJoint (maskLaw π d r) (observe (n+m)) (fun z => cnt (sites z.1 z.2) n) =
      (fun z : Raw (n+m) × Out (n+m) => fun i => π z.1 * q z.1 z.2 i) := by
    funext z i
    obtain ⟨x,y⟩ := z
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective x
    simp only [q,e.symm_apply_apply]
    exact table_for_word d r π a b y i
  rw [tab,conditional_entropy_mixture π q (n+1) hπ, ← e.sum_comp
    (fun x => π x * conditionalCutEntropy (q x) (n+1)),Fintype.sum_prod_type]
  · simp [q,e,Fin.appendEquiv_apply]; rfl
  · intro x o i
    apply Finset.sum_nonneg; intro z _
    split
    · exact mul_nonneg (row_nonneg d r hd hr _ _) (row_nonneg d r hd hr _ _)
    · rfl

theorem original_seam (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (P : Family) (n m : Nat) :
    conditionalCutEntropy (cutJoint (maskLaw (marginal P (n+m)) d (1-d)) (observe (n+m))
      (fun z => cnt (sites z.1 z.2) n)) (n+1) = BDC.MeanScore.seam d P n m := by
  simpa only [BDC.MeanScore.seam,marginal,List.ofFn_fin_append] using
    raw_mixture d (1-d) hd (sub_nonneg.mpr hd1) n m (marginal P (n+m)) (marginal_nonneg P _)

end BDC.SeamLaw
