import BDC.BlockVariance

namespace BDC.Chunk
open BDC.BlockVariance BDC.Cylinders BDC.Source BDC.Rate BDC.Information Finset
noncomputable section

def total (A : ℕ) (f : Word → ℝ) : ℕ → Word → ℝ
  | 0, _ => 0
  | n+1, w => f (w.take A) + total A f n (w.drop A)

theorem total_append (A : ℕ) (f : Word → ℝ) (n m : ℕ) (x y : Word) (hx : x.length = n*A) :
    total A f (n+m) (x++y) = total A f n x + total A f m y := by
  induction n generalizing x with
  | zero =>
    have : x = [] := List.length_eq_zero_iff.mp (by simpa using hx)
    simp [this,total]
  | succ n ih =>
    have hlen : A ≤ x.length := by rw [hx,Nat.succ_mul]; omega
    have rem : (x.drop A).length = n*A := by simp [hx,Nat.succ_mul]
    rw [Nat.succ_add]
    simp only [total,List.take_append_of_le_length hlen,List.drop_append_of_le_length hlen]
    rw [ih _ rem,add_assoc]

theorem total_bound (A : ℕ) (f : Word → ℝ) (M : ℝ) (h : ∀ w, w.length ≤ A → |f w| ≤ M)
    (n : ℕ) (w : Word) : |total A f n w| ≤ n*M := by
  induction n generalizing w with
  | zero => simp [total]
  | succ n ih =>
    have b := h (w.take A) (by simp)
    exact (abs_add_le ..).trans ((add_le_add b (ih _)).trans_eq (by push_cast; ring))

private theorem sum_pair {n m : ℕ} (f : Raw (n+m) → ℝ) :
    ∑ t, f t = ∑ u : Raw n, ∑ v : Raw m, f (Fin.append u v) :=
  ((Fin.appendEquiv n m).sum_comp f).symm.trans (Fintype.sum_prod_type ..)

theorem total_centered (P : Family) (hP : Stationary P) (A : ℕ) (f : Word → ℝ)
    (h0 : ∑ x : Raw A, marginal P A x * f (List.ofFn x) = 0) (n : ℕ) :
    ∑ x : Raw (n*A), marginal P (n*A) x * total A f n (List.ofFn x) = 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.succ_mul]
    rw [sum_pair]
    simp only [marginal, List.ofFn_fin_append]
    have split (u : Raw (n*A)) (v : Raw A) :
        total A f (n+1) (List.ofFn u ++ List.ofFn v) =
        total A f n (List.ofFn u) + f (List.ofFn v) := by
      rw [total_append A f n 1 _ _ (by simp)]
      simp [total,List.take_of_length_le (l := List.ofFn v) (by simp : (List.ofFn v).length ≤ A)]
    simp only [split,mul_add,Finset.sum_add_distrib]
    have one : (∑ u : Raw (n*A), ∑ v : Raw A, mass P (List.ofFn u ++ List.ofFn v) * f (List.ofFn v)) = 0 := by
      rw [Finset.sum_comm]
      simpa only [← Finset.sum_mul,sum_prefix P hP,marginal] using h0
    rw [one,add_zero]
    simpa only [← Finset.sum_mul,sum_suffix P hP,marginal] using ih

/-- At each doubling, g full A-blocks are dropped between two equal chunks.
Only the resulting statistic is pruned; the raw word conditioned on is ordinary. -/
theorem width_mul (n g A k : ℕ) : width (n*A) (g*A) k = width n g k * A := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [width,ih,Nat.add_mul]

theorem width_formula (n g k : ℕ) : width n g k + g = 2^k*(n+g) := by
  induction k with
  | zero => simp [width]
  | succ k ih => simp only [width,pow_succ]; nlinarith

/-- Count exactly the omitted blocks and bound their total absolute contribution. -/
theorem skipped_score (A n g : ℕ) (f : Word → ℝ) (M : ℝ)
    (bound : ∀ w, w.length ≤ A → |f w| ≤ M) (k : ℕ)
    (w : Raw (width (n*A) (g*A) k)) :
    |total A f (width n g k) (List.ofFn w) -
        (2:ℝ)^k * pruned (n*A) (g*A) (fun x => total A f n (List.ofFn x)) k w| ≤
      ((2:ℝ)^k-1)*g*M := by
  induction k with
  | zero => simp [width,pruned]
  | succ k ih =>
    let N := width (n*A) (g*A) k
    change Raw ((N+g*A)+N) at w
    let x := fun i : Fin N => w ((i.castAdd (g*A)).castAdd N)
    let z := fun i : Fin (g*A) => w ((i.natAdd N).castAdd N)
    let y := fun i : Fin N => w (i.natAdd (N+g*A))
    have full : w = Fin.append (Fin.append x z) y := by
      let t := fun i : Fin (N+g*A) => w (i.castAdd N)
      have e : Fin.append x z = t := Fin.append_castAdd_natAdd (f:=t)
      rw [e]
      exact (Fin.append_castAdd_natAdd (f:=w)).symm
    have whole : List.ofFn w = List.ofFn x ++ List.ofFn z ++ List.ofFn y := by calc
      _ = List.ofFn (Fin.append (Fin.append x z) y) := congrArg List.ofFn full
      _ = _ := by simp only [List.ofFn_fin_append]
    let S := fun v : Raw N => total A f (width n g k) (List.ofFn v)
    let T := fun v : Raw N => (2:ℝ)^k*pruned (n*A) (g*A) (fun u => total A f n (List.ofFn u)) k v
    have len (u : Raw N) : (List.ofFn u).length = width n g k*A := by simpa [N] using width_mul n g A k
    have add := total_append A f (width n g k+g) (width n g k) (List.ofFn x++List.ofFn z)
      (List.ofFn y) (by simp [Nat.add_mul,N,width_mul])
    have mid := total_append A f (width n g k) g (List.ofFn x) (List.ofFn z) (len x)
    change |total A f (width n g k+g+width n g k) (List.ofFn w) - (2:ℝ)^(k+1)*
      ((pruned _ _ _ k x + pruned _ _ _ k y)/2)| ≤ _
    rw [whole,add,mid]
    have ident : total A f (width n g k) (List.ofFn x) + total A f g (List.ofFn z) +
          total A f (width n g k) (List.ofFn y) -
          (2:ℝ)^(k+1)*((pruned _ _ (fun u => total A f n (List.ofFn u)) k x+
            pruned _ _ (fun u => total A f n (List.ofFn u)) k y)/2) =
          (S x-T x)+(S y-T y)+total A f g (List.ofFn z) := by dsimp [S,T]; rw [pow_succ]; ring
    rw [ident]
    have e₁ : |S x-T x| ≤ _ := ih x
    have e₂ : |S y-T y| ≤ _ := ih y
    have e₃ := total_bound A f M bound g (List.ofFn z)
    exact (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans
      ((add_le_add (add_le_add e₁ e₂) e₃).trans_eq (by rw [pow_succ];ring)))

end
end BDC.Chunk
