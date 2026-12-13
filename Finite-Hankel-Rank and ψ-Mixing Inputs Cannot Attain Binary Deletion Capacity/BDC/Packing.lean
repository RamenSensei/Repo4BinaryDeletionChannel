import BDC.Operational

/-! Finite hypothesis-test packing with a deterministic codebook and
decoder. Conditional expectation chooses the codebook coordinates; test
collisions count every other message, including repeated codewords. -/
namespace BDC.Packing
open scoped BigOperators
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def flag (p : Prop) : ℝ := by classical exact if p then 1 else 0
theorem flag_pos (p : Prop) : 0 ≤ flag p := by classical simp [flag]; split <;> norm_num

def cost (f : X → ℝ) (C : X → X → ℝ) {M : ℕ} (a : Fin M → X) :=
  ∑ j, (f (a j)+∑ t, if t=j then 0 else C (a j) (a t))

private theorem cost_cons (f : X → ℝ) (C : X → X → ℝ) {M : ℕ} (x : X) (a : Fin M → X) :
    cost f C (Fin.cons x a) = f x + cost (fun z => f z+C x z+C z x) C a := by
  simp only [cost,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,ite_true,Fin.succ_ne_zero,
    Ne.symm (Fin.succ_ne_zero _),ite_false,Fin.succ_inj,zero_add,Finset.sum_add_distrib]
  ring

private theorem below_mean (q f : X → ℝ) (nn : ∀ x,0≤q x) (total : ∑ x,q x=1) :
    ∃ x, f x ≤ ∑ t,q t*f t := by
  by_contra! h
  obtain ⟨x,_,hx⟩ := (Finset.sum_pos_iff_of_nonneg (fun x (_ : x∈Finset.univ) => nn x)).mp (by rw [total]; norm_num)
  let m := ∑ t,q t*f t
  have hh := Finset.sum_lt_sum (s:=Finset.univ) (f:=fun t => q t*m) (g:=fun t => q t*f t)
    (fun t _ => mul_le_mul_of_nonneg_left (h t).le (nn t))
    ⟨x,Finset.mem_univ _,mul_lt_mul_of_pos_left (h x) hx⟩
  rw [←Finset.sum_mul,total,one_mul] at hh
  exact lt_irrefl _ hh

/-- Derandomized finite packing bound, valid for arbitrary real miss and
pair functions. -/
theorem select (q f : X → ℝ) (C : X → X → ℝ) (nn : ∀ x,0≤q x) (total : ∑ x,q x=1) (M : ℕ) :
    let avg := ∑ x,q x*f x
    let pair := ∑ x,q x* ∑ z,q z*C x z
    ∃ a : Fin M → X, cost f C a ≤ M*avg + M*((M:ℝ)-1)*pair := by
  dsimp only
  induction M generalizing f with
  | zero => exact ⟨Fin.elim0,by simp [cost]⟩
  | succ M ih =>
    let pair := ∑ x,q x* ∑ z,q z*C x z
    let aux (x : X) := f x + M*(∑ z,q z*C x z) + M*(∑ z,q z*C z x)
    obtain ⟨x,b⟩ := below_mean q aux nn total
    have swap : (∑ t,q t*∑ z,q z*C z t)=pair := by
      simp only [pair,Finset.mul_sum]; rw [Finset.sum_comm]; simp only [mul_left_comm]
    have av : ∑ t,q t*aux t=(∑ t,q t*f t)+M*pair+M*pair := by
      simp only [aux,mul_add,Finset.sum_add_distrib]
      simp_rw [mul_left_comm (q _) (M:ℝ)]; simp only [←Finset.mul_sum,swap,pair]
    rw [av] at b
    obtain ⟨a,ha⟩ := ih (fun z => f z + C x z + C z x)
    refine ⟨Fin.cons x a,?_⟩
    rw [cost_cons]
    simp only [mul_add,Finset.sum_add_distrib] at ha
    dsimp only [aux] at b
    change f x+cost _ _ _ ≤ (↑(M+1):ℝ)*_ + (↑(M+1):ℝ)*(_-1)*pair
    change _ ≤ _ + (M:ℝ)*(M-1)*pair at ha
    push_cast
    linear_combination (norm := (ring_nf; rfl)) b+ha

/-- A fixed-length decoder selects a passing message if one exists. -/
def decode {M : ℕ} (pos : 0<M) (a : Fin M → X) (test : X → Y → Prop) (y : Y) : Fin M := by
  classical
  exact if h : ∃ j,test (a j) y then Classical.choose h else ⟨0,pos⟩

omit [Fintype X] [Fintype Y] in
private theorem miss_le {M : ℕ} (pos : 0<M) (a : Fin M → X) (test : X → Y → Prop) (j : Fin M) (y : Y) :
    flag (decode pos a test y≠j) ≤ flag (¬test (a j) y) + ∑ t,if t=j then 0 else flag (test (a t) y) := by
  classical
  have non (t : Fin M) : 0≤(if t=j then 0 else flag (test (a t) y)) := by split <;> first | rfl | apply flag_pos
  by_cases hj : test (a j) y
  · have ex : ∃ t,test (a t) y := ⟨j,hj⟩
    have hh := Classical.choose_spec ex
    by_cases h : Classical.choose ex=j
    · simp [decode,ex,h,flag,hj]; exact Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num
    · have hsingle := Finset.single_le_sum (s:=Finset.univ) (fun t _ => non t) (Finset.mem_univ (Classical.choose ex))
      simpa [decode,ex,h,flag,hj,hh] using hsingle
  · have se := Finset.sum_nonneg (s:=Finset.univ) (fun t _ => non t)
    have one : flag (decode pos a test y≠j) ≤ 1 := by unfold flag; split <;> norm_num
    simpa [flag,hj] using one.trans (le_add_of_nonneg_right se)

theorem one_shot (q : X → ℝ) (W : X → Y → ℝ) (test : X → Y → Prop)
    (nn : ∀ x,0≤q x) (total : ∑ x,q x=1) (wn : ∀ x y,0≤W x y) (wt : ∀ x, ∑ y,W x y=1)
    {F : ℝ} (falseAlarm : ∀ y, ∑ x,q x*flag (test x y) ≤ F) (M : ℕ) (pos : 0<M) :
    ∃ (a : Fin M → X) (dec : Y → Fin M),
      (∑ j, ∑ y,W (a j) y * flag (dec y≠j))/M ≤
      (∑ x,q x*∑ y,W x y*flag (¬test x y)) + M*F := by
  classical
  let f (x : X) := ∑ y,W x y*flag (¬test x y)
  let C (x z : X) := ∑ y,W x y*flag (test z y)
  have cond (x : X) : ∑ z,q z*C x z ≤ F := by
    simp only [C,Finset.mul_sum]; rw [Finset.sum_comm]
    calc
      _ = ∑ y,W x y*(∑ z,q z*flag (test z y)) := by simp only [Finset.mul_sum,mul_left_comm]
      _ ≤ ∑ y,W x y*F := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (falseAlarm y) (wn ..))
      _ = F := by rw [←Finset.sum_mul,wt,one_mul]
  have pairBound : (∑ x,q x*∑ z,q z*C x z) ≤ F := calc
    _ ≤ ∑ x,q x*F := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (cond x) (nn x))
    _ = _ := by rw [←Finset.sum_mul,total,one_mul]
  obtain ⟨a,ha⟩ := select q f C nn total M
  refine ⟨a,decode pos a test,?_⟩
  have per (j : Fin M) :
      ∑ y,W (a j) y * flag (decode pos a test y≠j) ≤ f (a j)+∑ t,if t=j then 0 else C (a j) (a t) := by
    calc
      _ ≤ ∑ y,W (a j) y*(flag (¬test (a j) y)+∑ t,if t=j then 0 else flag (test (a t) y)) :=
        Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (miss_le pos a test j y) (wn ..))
      _ = _ := by
        simp only [f,C,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_ite,mul_zero]
        congr 1; rw [Finset.sum_comm]; simp only [Finset.sum_ite_irrel,Finset.sum_const_zero]
  have e := (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => per j)).trans ha
  have mp : (0:ℝ)<M := Nat.cast_pos.mpr pos
  have m1 : (1:ℝ)≤M := Nat.one_le_cast.mpr pos
  have f0 : 0 ≤ F := by
    have p0 : 0 ≤ ∑ x,q x*∑ z,q z*C x z := by
      exact Finset.sum_nonneg (fun x _ => mul_nonneg (nn x) (Finset.sum_nonneg (fun z _ =>
        mul_nonneg (nn z) (Finset.sum_nonneg (fun y _ => mul_nonneg (wn x y) (flag_pos _))))))
    exact p0.trans pairBound
  have useF := mul_le_mul_of_nonneg_left pairBound (mul_nonneg mp.le (sub_nonneg.mpr m1))
  apply (div_le_iff₀ mp).mpr
  change _ ≤ ((∑ x,q x*f x)+M*F)*M
  nlinarith only [e,useF,mul_nonneg mp.le f0]

end
end BDC.Packing
