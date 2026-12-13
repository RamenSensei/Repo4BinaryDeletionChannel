import BDC.RestrictedMax
import Mathlib.Analysis.Convex.Jensen

namespace BDC.Sliding
open BDC.Rate BDC.Cylinders BDC.Source BDC.Information BDC.ShiftAverage
open Finset
noncomputable section

/-- Block information of a prefix of a one-sided law, with no stationarity assumption. -/
def info (d : ℝ) (f : Word → ℝ) (n : ℕ) : ℝ :=
  mutualInfoBits d (1-d) (fun x : Raw n => f (List.ofFn x))

theorem suffix_total (f : Word → ℝ) (hf : OneSided f) (n : ℕ) (u : Word) :
    ∑ y : Raw n, f (u++List.ofFn y) = f u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    rw [← e.sum_comp (fun y => f (u++List.ofFn y)), Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [e, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    have w := congrArg₂ (·+·) (ih (u++[true])) (ih (u++[false]))
    simpa only [List.append_assoc,List.singleton_append] using w.trans ((add_comm ..).trans (hf.2.2 u).symm)

theorem shift_prefix (f : Word → ℝ) (n : ℕ) (v : Word) :
    ∑ x : Raw n, f (List.ofFn x ++ v) = shiftBy n f v := by
  induction n generalizing f v with
  | zero => simp [shiftBy]
  | succ n ih =>
    let e := Fin.appendEquiv n 1 (α:=Bool)
    rw [← e.sum_comp (fun x => f (List.ofFn x++v)), Fintype.sum_prod_type, Finset.sum_comm]
    simp only [e,Fin.appendEquiv,Equiv.coe_fn_mk,List.ofFn_fin_append,List.append_assoc,ih]
    let t := Equiv.funUnique (Fin 1) Bool
    rw [← t.symm.sum_comp (fun x : Raw 1 => shiftBy n f (List.ofFn x ++ v)),Fintype.sum_bool]
    simp [t,Equiv.funUnique,shiftBy,shift_apply,add_comm]

theorem shift_add (i j : ℕ) (f : Word → ℝ) : shiftBy j (shiftBy i f) = shiftBy (i+j) f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change shiftOp (shiftBy j (shiftBy i f)) = shiftOp (shiftBy (i+j) f)
    rw [ih]

theorem split_info {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (f : Word → ℝ) (hf : OneSided f)
    (n m : ℕ) : info d f (n+m) ≤ info d f n + info d (shiftBy n f) m := by
  have h1 : (∑ x : Raw (n+m), f (List.ofFn x)) = 1 := by simpa [hf.1] using suffix_total f hf (n+m) []
  have h := BDC.Subadditivity.block_append_le d (1-d) hd (sub_nonneg.mpr hd1) (by ring)
    (n:=n) (m:=m) (fun x => f (List.ofFn x)) (fun _ => hf.2.1 _) h1
  simpa only [info,List.ofFn_fin_append,suffix_total f hf,shift_prefix] using h

theorem info_nonneg {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (f : Word → ℝ) (hf : OneSided f)
    (n : ℕ) : 0 ≤ info d f n := by
  apply mutualInfo_nonneg hd (sub_nonneg.mpr hd1) _ (fun x => hf.2.1 _)
  simpa [hf.1] using suffix_total f hf n []

theorem linear_upper {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (f : Word → ℝ) (hf : OneSided f)
    (n : ℕ) : info d f n ≤ (n:ℝ)*blockCapacity d 1 := by
  induction n generalizing f with
  | zero =>
    simp [info,mutualInfoBits,Channel.sumWords,outputMass,Channel.row,Channel.expect,hf.1,Real.negMulLog]
  | succ n ih =>
    have h := split_info hd hd1 f hf n 1
    have law := shiftBy_oneSided f hf n
    let p : InputLaw 1 := ⟨fun x => shiftBy n f (List.ofFn x),fun _ => law.2.1 _,
      by simpa [law.1] using suffix_total _ law 1 []⟩
    exact h.trans ((add_le_add (ih _ hf) (le_blockCapacity d 1 p)).trans_eq (by push_cast; ring))

/-- The arithmetic sliding-window step, independently of any stochastic law.
b(t) is information from site t to the right endpoint, a(t) is one m-block. -/
theorem sum_sliding (n m : ℕ) (hm : m ≤ n) (b a : ℕ → ℝ) (K : ℝ)
    (ahead : ∀ t < n-m, b t ≤ a t+b (t+m)) (nonneg : ∀ t, 0 ≤ a t)
    (edge : ∀ t ∈ Ico (n-m) n, b t ≤ (m:ℝ)*K) :
    (∑ t ∈ range m, b t) ≤ (∑ t ∈ range n, a t) + (m:ℝ)^2*K := by
  have hsum : (∑ t ∈ range (n-m), b t) ≤ (∑ t ∈ range (n-m), a t) + ∑ t ∈ range (n-m), b (t+m) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun t ht => ahead t (mem_range.mp ht)
  have tail : (∑ t ∈ Ico (n-m) n, b t) ≤ (m:ℝ)^2*K := by
    calc
      _ ≤ ∑ _t ∈ Ico (n-m) n, (m:ℝ)*K := sum_le_sum edge
      _ = _ := by simp [Nat.sub_sub_self hm, pow_two,mul_assoc]
  have small : (∑ t ∈ range (n-m), a t) ≤ ∑ t ∈ range n, a t :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le n m)) fun t _ _ => nonneg t
  have e := sum_range_add b m (n-m)
  have e' := sum_range_add_sum_Ico b (Nat.sub_le n m)
  simp only [Nat.add_sub_of_le hm, Nat.add_comm m] at e
  linarith

end
end BDC.Sliding
