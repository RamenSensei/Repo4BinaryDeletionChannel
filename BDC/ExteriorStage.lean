import BDC.ActualSeam
import BDC.FalseProbe

/-! The finite exterior really has a random number of surviving bits. -/
namespace BDC.ExteriorStage
open BDC.Channel BDC.Information BDC.Localization BDC.MaskWindow BDC.Probe BDC.Cuts
open BDC.Source BDC.Rate BDC.ActualSeam
open BDC.Cylinders (Stationary Family)

private theorem mask_const {n : Nat} (d r : ℝ) (hdr : d+r=1) (x : Raw n) (b : ℝ) :
    maskAvg d r x (fun _ => b)=b := by simp [maskAvg,← Finset.sum_mul,mask_total _ hdr]

private theorem raw_take {a b : Nat} (x u : Raw a) (y v : Raw b) :
    raw ((sites x u++sites y v).take a) = List.ofFn x := by
  have t := List.take_left (l₁:=sites x u) (l₂:=sites y v)
  rw [sites_len] at t; rw [t,raw_sites]

private theorem drop_sites {a b : Nat} (x u : Raw a) (y v : Raw b) :
    (sites x u++sites y v).drop a = sites y v := by
  have t := List.drop_left (l₁:=sites x u) (l₂:=sites y v)
  rwa [sites_len] at t

/-- Average over the probe's raw word and every exterior mask. No marked
synchronization word is adjoined to the channel output. -/
theorem right_pair (d : ℝ) (P : Family) (Q : Word → ℝ) (a b o k m : Nat) (α : ℝ) :
    E d (1-d) P (a+b) (fun s => falseAt d Q (raw (s.take a)) (trace (s.drop a)) o k m α) =
      ∑ u : Raw a, falseMass d P Q (List.ofFn u) b o k m α := by
  classical
  unfold E
  rw [sum_pair]
  apply Finset.sum_congr rfl; intro u _
  rw [falseMass_eq]
  apply Finset.sum_congr rfl; intro v _
  rw [maskAvg_append]
  simp only [marginal,List.ofFn_fin_append]
  congr 1
  let f (z : Word) := falseAt d Q (List.ofFn u) z o k m α
  have one (w : Raw a) : maskAvg d (1-d) v (fun s => falseAt d Q
      (raw ((sites u w++s).take a)) (trace ((sites u w++s).drop a)) o k m α) =
      expect d (1-d) (List.ofFn v) f := by
    unfold maskAvg; simp only [raw_take,drop_sites]
    exact mask_dot d (1-d) v f
  change (∑ w : Raw a, maskWeight d (1-d) w * maskAvg d (1-d) v (fun s =>
    falseAt d Q (raw ((sites u w++s).take a)) (trace ((sites u w++s).drop a)) o k m α)) = _
  simp only [one,← Finset.sum_mul,mask_total _ (show d+(1-d)=1 by ring),one_mul]
  rfl

theorem right_window (d : ℝ) (P : Family) (hP : Stationary P) (Q : Word → ℝ)
    (n a w g o k m : Nat) (h : a+(w+g)≤n) (α B : ℝ)
    (bd : ∀ u, falseMass d P Q u g o k m α ≤ B*BDC.Cylinders.mass P u*Real.exp (-(m:ℝ)*α)) :
    E d (1-d) P n (fun s =>
      let sub := (s.drop a).take (w+g)
      falseAt d Q (raw (sub.take w)) (trace (sub.drop w)) o k m α) ≤ B*Real.exp (-(m:ℝ)*α) := by
  rw [subwindow d (1-d) (by ring) P hP n a (w+g) h
    (fun s => falseAt d Q (raw (s.take w)) (trace (s.drop w)) o k m α),right_pair]
  refine (Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => bd (List.ofFn u))).trans_eq ?_
  rw [← Finset.sum_mul,← Finset.mul_sum]
  have total := marginal_total P hP w
  unfold marginal at total; rw [total,mul_one]

/-- The mask expectation for an exterior before a fixed probe. The supplied
function takes the unmarked exterior trace in the original left-to-right order. -/
theorem left_pair (d : ℝ) (P : Family) (F : Word → Word → ℝ) (a w : Nat) :
    E d (1-d) P (a+w) (fun s => F (raw (s.drop a)) (trace (s.take a))) =
      ∑ u : Raw w, ∑ v : Raw a, BDC.Cylinders.mass P (List.ofFn v ++ List.ofFn u) *
        expect d (1-d) (List.ofFn v) (F (List.ofFn u)) := by
  unfold E
  rw [sum_pair,Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  rw [maskAvg_append]
  simp only [marginal,List.ofFn_fin_append]
  congr 1
  have one (b : Raw a) : maskAvg d (1-d) u (fun s =>
      F (raw ((sites v b++s).drop a)) (trace ((sites v b++s).take a))) =
      F (List.ofFn u) (trace (sites v b)) := by
    unfold maskAvg; simp only [drop_sites,raw_sites]
    have eq (z : Raw w) : (sites v b++sites u z).take a=sites v b := by
      have hh := List.take_left (l₁:=sites v b) (l₂:=sites u z); rwa [sites_len] at hh
    simp only [eq,← Finset.sum_mul,mask_total _ (show d+(1-d)=1 by ring),one_mul]
  change (∑ b : Raw a, maskWeight d (1-d) b * maskAvg d (1-d) u (fun s =>
      F (raw ((sites v b++s).drop a)) (trace ((sites v b++s).take a)))) = _
  simp only [one]
  exact mask_dot d (1-d) v (F (List.ofFn u))

end BDC.ExteriorStage
