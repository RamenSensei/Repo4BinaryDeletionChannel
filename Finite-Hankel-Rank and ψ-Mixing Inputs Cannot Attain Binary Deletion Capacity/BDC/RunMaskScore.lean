import BDC.PositiveRunGroups

/-! Local witnesses for surviving alternating runs and for two positive
lengths that coalesce in the unmarked trace. -/
namespace BDC.RunMaskScore
open BDC.PositiveRunGroups Finset
noncomputable section

def colors (b : Bool) : List Bool → List Bool
  | [] => []
  | keep::tail => if keep then b::colors (!b) tail else colors (!b) tail

def weight (q : ℝ) (b : Bool) := if b then 1-q else q

private def mean (q : ℝ) : ℕ → (List Bool→ℝ) → ℝ
  | 0,f => f []
  | n+1,f => q*mean q n (fun t=>f (false::t))+(1-q)*mean q n (fun t=>f (true::t))

private theorem sum_mean (q : ℝ) (n : ℕ) (f : List Bool→ℝ) :
    (∑ a : Fin n→Bool, iid (weight q) n a * f (List.ofFn a)) = mean q n f := by
  induction n generalizing f with
  | zero => simp [iid,mean]
  | succ n ih =>
    rw [PositiveRunGroups.sum_cons,Fintype.sum_bool]
    simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,weight,if_true,Bool.false_eq_true,if_false,mean]
    rw [ih (fun t=>f (true::t)),ih (fun t=>f (false::t))]
    ring

private theorem mean_nonneg {q : ℝ} (hq : 0≤q) (ht : q≤1) (n : ℕ) (f : List Bool→ℝ)
    (fn : ∀ l,0≤f l) : 0≤mean q n f := by
  induction n generalizing f with
  | zero => exact fn []
  | succ n ih => exact add_nonneg (mul_nonneg hq (ih _ (fun t=>fn _))) (mul_nonneg (sub_nonneg.mpr ht) (ih _ (fun t=>fn _)))

private theorem mean_const (q : ℝ) (n : ℕ) (x : ℝ) : mean q n (fun _=>x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mean,ih];ring

private theorem mean_add (q : ℝ) (n : ℕ) (f g : List Bool→ℝ) :
    mean q n (fun t=>f t+g t) = mean q n f+mean q n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [mean,ih (fun t=>f (false::t)) (fun t=>g (false::t)),ih (fun t=>f (true::t)) (fun t=>g (true::t))]
    ring

private def bonus (D : ℝ) (b : Bool) (t : List Bool) := if t.head?=some b then 0 else D

private theorem cn {H J : ℝ} (h0 : 0≤H) (h1 : H≤J) (b : Bool) (t : List Bool) :
    0≤credit H J b t := by
  cases t with
  | nil => exact h0
  | cons c t => simp only [credit];split_ifs <;> linarith

private theorem sn {H J : ℝ} (h0 : 0≤H) (h1 : H≤J) (t : List Bool) : 0≤score H J t := by
  induction t with
  | nil => rfl
  | cons b t ih => exact add_nonneg (cn h0 h1 b t) ih

private def second (q D : ℝ) (b : Bool) (n : ℕ) := mean q n (fun t=>bonus D b (colors (!b) t))
private def first (q H J : ℝ) (b : Bool) (n : ℕ) := mean q n (fun t=>credit H J b (colors (!b) t))
private def expected (q H J : ℝ) (b : Bool) (n : ℕ) := mean q n (fun t=>score H J (colors b t))

private theorem second_one (q D : ℝ) (b : Bool) (n : ℕ) :
    second q D b (n+1)=q*mean q n (fun t=>bonus D b (colors b t))+(1-q)*D := by
  cases b <;> simp [second,mean,colors,bonus,mean_const]

private theorem second_two (q D : ℝ) (b : Bool) (n : ℕ) :
    second q D b (n+2)=q^2*second q D b n+(1-q)*D := by
  rw [second_one]
  cases b <;> simp [second,mean,colors,bonus,mean_const] <;> ring

private theorem second_lower {q D : ℝ} (hq : 0≤q) (ht : q≤1) (hD : 0≤D) (n : ℕ) (b : Bool) :
    (1-q)*(1+q^2)*D ≤ second q D b (n+3) := by
  have rest : 0≤mean q n (fun t=>bonus D b (colors b t)) :=
    mean_nonneg hq ht _ _ (by intro t;dsimp [bonus];split <;> first | rfl | exact hD)
  rw [second_two,second_one]
  nlinarith only [mul_nonneg (pow_nonneg hq 3) rest]

private theorem first_two (q H J : ℝ) (b : Bool) (n : ℕ) :
    first q H J b (n+2)=q^2*first q H J b n+q*(1-q)*second q (J-H) b n+(1-q)*H := by
  cases b <;> simp [first,second,mean,colors,credit,bonus,mean_const] <;> ring

private theorem first_lower {q H J : ℝ} (hq : 0≤q) (ht : q≤1) (hH : 0≤H) (hJ : H≤J) (n : ℕ) (b : Bool) :
    (1-q)*(1+q^2)*(H+q*(1-q)*(1+q^2)*(J-H)) ≤ first q H J b (n+7) := by
  have z : 0≤first q H J b (n+3) := mean_nonneg hq ht _ _ (fun t=>cn hH hJ ..)
  have a := second_lower hq ht (sub_nonneg.mpr hJ) n b
  have b' := second_lower hq ht (sub_nonneg.mpr hJ) (n+2) b
  rw [first_two,first_two]
  nlinarith only [mul_nonneg (pow_nonneg hq 4) z,
    mul_le_mul_of_nonneg_left a (mul_nonneg (pow_nonneg hq 3) (sub_nonneg.mpr ht)),
    mul_le_mul_of_nonneg_left b' (mul_nonneg hq (sub_nonneg.mpr ht))]

private theorem expected_succ (q H J : ℝ) (b : Bool) (n : ℕ) :
    expected q H J b (n+1)= expected q H J (!b) n + (1-q)*first q H J b n := by
  simp only [expected,first,mean,colors,Bool.false_eq_true,if_false,if_true,score]
  rw [mean_add q n (fun t=>credit H J b (colors (!b) t)) (fun t=>score H J (colors (!b) t))]
  ring

/-- Starting at either polarity, each position with seven successors can
witness an ordinary group or an additional coalescing segment. -/
theorem average_score (n : ℕ) (q : ℝ) (hq : 0≤q) (ht : q≤1) (H J : ℝ) (hH : 0≤H) (hJ : H≤J) :
    ((n-7:ℕ):ℝ)*((1-q)^2*(1+q^2)*(H+q*(1-q)*(1+q^2)*(J-H))) ≤
      ∑ m : Fin n→Bool,(∏ i, if m i then 1-q else q)*score H J (colors false (List.ofFn m)) := by
  let G := (1-q)^2*(1+q^2)*(H+q*(1-q)*(1+q^2)*(J-H))
  have all (k : ℕ) (b : Bool) : ((k-7:ℕ):ℝ)*G ≤ expected q H J b k := by
    induction k generalizing b with
    | zero => simp [expected,mean,colors,score]
    | succ k ih =>
      by_cases good : 7≤k
      · obtain ⟨j,rfl⟩ : ∃j,k=j+7 := ⟨k-7,by omega⟩
        rw [expected_succ]
        have prev := ih (!b)
        have cost := mul_le_mul_of_nonneg_left (first_lower hq ht hH hJ j b) (sub_nonneg.mpr ht)
        simp only [show j+7+1-7=j+1 by omega,show j+7-7=j by omega,Nat.cast_add,Nat.cast_one] at *
        dsimp only [G] at *
        nlinarith only [prev,cost]
      · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,zero_mul]
        exact mean_nonneg hq ht _ _ (fun l=>sn hH hJ _)
  have eq := sum_mean q n (fun l=>score H J (colors false l))
  exact (all n false).trans_eq eq.symm

end
end BDC.RunMaskScore
