import BDC.MultiCut

namespace BDC.EntropyMaps
open BDC.Subadditivity BDC.RowSplit Finset
noncomputable section

theorem weighted {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (q : X → ℝ)
    (f : X → Y) (g : Y → ℝ) : ∑ y, push f q y * g y = ∑ x, q x*g (f x) := by
  simp only [push,sum_mul]; rw [sum_comm]
  apply sum_congr rfl; intro x _
  simp [ite_mul]

theorem push_pos_at {X Y : Type*} [Fintype X] [DecidableEq Y] (q : X → ℝ) (hq : ∀ x, 0 ≤ q x)
    (f : X → Y) (x : X) : q x ≤ push f q (f x) := by
  have t := single_le_sum (f:=fun z => if f z=f x then q z else 0)
    (fun z (_ : z ∈ univ) => by split <;> first | exact hq z | rfl) (mem_univ x)
  simpa [push] using t

theorem entropy_image {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) (f : X → Y) : entropy (push f q) ≤ entropy q := by
  unfold entropy; apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  rw [weighted]
  apply neg_le_neg; apply sum_le_sum;intro x _
  rcases (hq x).eq_or_lt with h|h
  · simp [← h]
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (push_pos_at q hq f x)) h.le

/-- Two observed variables that recover a sample can jointly encode all its entropy. -/
theorem entropy_injective_pair {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z] (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) (tot : ∑ x, q x = 1)
    (f : X → Y) (g : X → Z) (inj : Function.Injective (fun x => (f x,g x))) :
    entropy q ≤ entropy (push f q) + entropy (push g q) := by
  classical
  let R := push f q
  let S := push g q
  let F := fun yz : Y × Z => R yz.1 * S yz.2
  let code := fun x => (f x,g x)
  have nn (h : X → Y) (y) : 0 ≤ push h q y := sum_nonneg (fun x _ => by split <;> first | exact hq x | rfl)
  have sn (y) : 0 ≤ S y := sum_nonneg (fun x _ => by split <;> first | exact hq x | rfl)
  have full : ∑ yz, F yz = 1 := by
    simp only [F,Fintype.sum_prod_type,←mul_sum,←sum_mul,R,S,sum_push,tot,one_mul]
  have sub : ∑ x, F (code x) ≤ 1 := by
    rw [← full,← sum_image (f:=F) inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => mul_nonneg (nn _ _) (sn _))
  have pos (x) (hx : 0 < q x) : 0 < R (f x) ∧ 0 < S (g x) :=
    ⟨hx.trans_le (push_pos_at _ hq _ x),hx.trans_le (push_pos_at _ hq _ x)⟩
  have b (x) : q x - F (code x) ≤ q x*Real.log (q x) -
      (q x*Real.log (R (f x)) + q x*Real.log (S (g x))) := by
    rcases (hq x).eq_or_lt with hx|hx
    · simpa only [← hx,zero_sub,zero_mul,zero_add,sub_zero,neg_nonpos] using mul_nonneg (nn f (f x)) (sn (g x))
    · have hpos := pos x hx
      have v := Real.log_le_sub_one_of_pos (div_pos (mul_pos hpos.1 hpos.2) hx)
      rw [Real.log_div (mul_pos hpos.1 hpos.2).ne' hx.ne',Real.log_mul hpos.1.ne' hpos.2.ne'] at v
      have v' := mul_le_mul_of_nonneg_right v hx.le
      simp only [sub_mul,div_mul_cancel₀ _ hx.ne',one_mul] at v'
      dsimp [F,code]; linarith
  have h := sum_le_sum (s:=univ) (fun x _ => b x)
  simp only [sum_sub_distrib,sum_add_distrib,tot] at h
  unfold entropy
  rw [← add_div]; apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  simp only [Real.negMulLog, neg_mul,sum_neg_distrib,weighted]
  change -(∑ x, q x*Real.log (q x)) ≤ -(∑ x, q x*Real.log (R (f x))) + -(∑ x, q x*Real.log (S (g x)))
  linarith

end
end BDC.EntropyMaps
