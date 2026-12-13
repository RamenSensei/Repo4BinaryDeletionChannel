import BDC.MaskLinear
import BDC.ActualSeam
import BDC.Buffers

/-! Exact finite distributions for conditioning on a separated opposite-side raw word. -/
namespace BDC.CoreWindow
open BDC.Channel BDC.Information BDC.Localization BDC.MaskWindow BDC.ActualSeam
open BDC.Source
open BDC.Cylinders (Stationary Family)

private theorem mask_const {n : Nat} {d r : ℝ} (hdr : d+r=1) (x : Raw n) (b : ℝ) :
    maskAvg d r x (fun _ => b)=b := by simp [maskAvg,← Finset.sum_mul,mask_total _ hdr]

private theorem raw_core {t g k : Nat} {d r : ℝ} (hdr : d+r=1) (F : Sites → ℝ)
    (x : Raw t) (b : Raw g) (y v : Raw k) :
    maskAvg d r (Fin.append (Fin.append x b) y)
      (fun s => if raw (s.drop (t+g))=List.ofFn v then F (s.take t) else 0) =
      if y=v then maskAvg d r x F else 0 := by
  classical
  rw [maskAvg_append,maskAvg_append]
  have atMask (u : Raw t) (w : Raw g) (z : Raw k) : raw (((sites x u++sites b w)++sites y z).drop (t+g)) = List.ofFn y ∧
      (((sites x u++sites b w)++sites y z).take t)=sites x u := by
    have hg : (sites x u ++ sites b w).length=t+g := by simp [sites_len]
    have ht := List.take_left (l₁:=sites x u) (l₂:=sites b w++sites y z)
    rw [sites_len] at ht
    have hh := List.drop_left (l₁:=sites x u++sites b w) (l₂:=sites y z)
    rw [hg] at hh
    exact ⟨by rw [hh,raw_sites], by rwa [List.append_assoc]⟩
  unfold maskAvg
  simp only [fun u w z => (atMask u w z).1, fun u w z => (atMask u w z).2,List.ofFn_inj,
    ← Finset.sum_mul,mask_total _ hdr,one_mul]
  by_cases h : y=v <;> simp [h]

private theorem core_short {d r : ℝ} (hdr : d+r=1) (P : Family) (t g k : Nat)
    (v : Raw k) (F : Sites → ℝ) :
    E d r P (t+g+k) (fun s => if raw (s.drop (t+g))=List.ofFn v then F (s.take t) else 0) =
      ∑ x : Raw t, joint P g (List.ofFn x) (List.ofFn v)*maskAvg d r x F := by
  classical
  unfold E
  rw [sum_pair,sum_pair]
  apply Finset.sum_congr rfl; intro x _
  unfold joint
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _
  simp only [raw_core hdr F x b,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    marginal,List.ofFn_fin_append]

/-- Cylinder weight for any nonnegative statistic of the entire finite
masked side, with another arbitrary raw suffix after the conditioned word. -/
theorem core_weight_of_suffix {d r : ℝ} (hdr : d+r=1) (P : Family)
    (hP : ∀ (l : Nat) (u : Word), ∑ z : Raw l, BDC.Cylinders.mass P (u++List.ofFn z)=BDC.Cylinders.mass P u) (t g k tail : Nat)
    (v : Raw k) (F : Sites → ℝ) :
    E d r P (t+g+k+tail) (fun s => if raw ((s.drop (t+g)).take k)=List.ofFn v then F (s.take t) else 0) =
      ∑ x : Raw t, joint P g (List.ofFn x) (List.ofFn v)*maskAvg d r x F := by
  let G (s : Sites) := if raw (s.drop (t+g))=List.ofFn v then F (s.take t) else 0
  have eq (s : Sites) : G (s.take (t+g+k)) =
      (if raw ((s.drop (t+g)).take k)=List.ofFn v then F (s.take t) else 0) := by
    simp [G,List.drop_take,List.take_take,Nat.min_eq_left (show t≤t+g+k by omega)]
  simp_rw [← eq]
  rw [E_take_of_suffix d r hdr P hP (t+g+k) tail G]
  exact core_short hdr P t g k v F

theorem core_weight {d r : ℝ} (hdr : d+r=1) (P : Family) (hP : Stationary P) (t g k tail : Nat)
    (v : Raw k) (F : Sites → ℝ) :
    E d r P (t+g+k+tail) (fun s => if raw ((s.drop (t+g)).take k)=List.ofFn v then F (s.take t) else 0) =
      ∑ x : Raw t, joint P g (List.ofFn x) (List.ofFn v)*maskAvg d r x F :=
  core_weight_of_suffix hdr P (BDC.Rate.sum_suffix P hP) t g k tail v F

theorem core_upper {d r : ℝ} (hd : 0≤d) (hr : 0≤r) (hdr : d+r=1)
    (P : Family) (hP : Stationary P) {g₀ : Nat} {c C : ℝ} (bounds : ProductBounds P g₀ c C)
    (t g k tail : Nat) (hg : g₀≤g) (v : Raw k) (F : Sites → ℝ) (hF : ∀ s, 0≤F s) :
    E d r P (t+g+k+tail) (fun s => if raw ((s.drop (t+g)).take k)=List.ofFn v then F (s.take t) else 0) ≤
      C * BDC.Cylinders.mass P (List.ofFn v) * E d r P t F := by
  rw [core_weight hdr P hP t g k tail v F]
  unfold E
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro x _
  have hn : 0≤maskAvg d r x F := Finset.sum_nonneg fun u _ => mul_nonneg (weight_nonneg hd hr _) (hF _)
  exact (mul_le_mul_of_nonneg_right ((bounds g hg _ _).2) hn).trans_eq (by unfold marginal; ring)

end BDC.CoreWindow
