import BDC.BlockLower
import BDC.Tiling
import BDC.RunCapacity

/-! The rate cost of independent random restarts. The reset locations and
the lengths of their traces are hidden from the communication receiver. -/
namespace BDC.ResetRate
open BDC.Channel BDC.Information BDC.Rate BDC.Subadditivity BDC.Source BDC.IndependentBlocks
open BDC.Cylinders (Stationary Family mass)
open Finset Filter Topology
noncomputable section

/-- Cylinder identity obtained by conditioning on the first reset strictly
inside the word. Index zero is the first possible cut, following bit zero. -/
def Renewal (P Q : Family) (θ : ℝ) : Prop :=
  ∀ (b : Bool) (w : Word), mass Q (b::w) = (1-θ)^w.length*mass P (b::w) +
    ∑ i : Fin w.length, θ*(1-θ)^i.val * mass P ((b::w).take (i.val+1)) * mass Q ((b::w).drop (i.val+1))

private theorem total_w (θ : ℝ) (n : ℕ) :
    (1-θ)^n + ∑ i : Fin n, θ*(1-θ)^i.val = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ]
    simp_rw [← mul_assoc,← sum_mul]
    linear_combination (1-θ)*ih

private theorem expected_cuts (θ : ℝ) (n : ℕ) :
    (∑ i : Fin n, θ*(1-θ)^i.val*(1+θ*((n:ℝ)-i.val-1))) = (n:ℝ)*θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,Nat.cast_succ,Nat.cast_zero,pow_zero,mul_one,sub_zero]
    have each (i : Fin n) : θ*(1-θ)^(i.val+1)*(1+θ*((n+1:ℝ)-(i.val+1)-1)) =
      (θ*(1-θ)^i.val*(1+θ*((n:ℝ)-i.val-1)))*(1-θ) := by rw [pow_succ];ring
    simp only [each,←sum_mul,ih]
    ring

private def cut (P Q : Family) (n j : ℕ) (x : Raw n) :=
  mass P ((List.ofFn x).take j) * mass Q ((List.ofFn x).drop j)

private theorem cut_lower {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (P Q : Family)
    (hp : Stationary P) (hq : Stationary Q) (a b : ℕ) :
    blockInfo d P a + blockInfo d Q b - cost d (1-d) a ≤
      mutualInfoBits d (1-d) (cut P Q (a+b) a) := by
  let p : InputLaw a := ⟨marginal P a,marginal_nonneg P _,marginal_total P hp _⟩
  let q : InputLaw b := ⟨marginal Q b,marginal_nonneg Q _,marginal_total Q hq _⟩
  have eq : (product p q).val = cut P Q (a+b) a := by
    funext x
    obtain ⟨⟨u,v⟩,rfl⟩ := (Fin.appendEquiv (α:=Bool) a b).surjective x
    have e : (product p q).val (Fin.appendEquiv a b (u,v)) = p.val u * q.val v := by
      change p.val _ * q.val _ = _
      rw [Equiv.symm_apply_apply]
    rw [e]
    have left := List.take_left (l₁:=List.ofFn u) (l₂:=List.ofFn v)
    have right := List.drop_left (l₁:=List.ofFn u) (l₂:=List.ofFn v)
    simp only [List.length_ofFn] at left right
    simp only [Fin.appendEquiv,Equiv.coe_fn_mk,cut,List.ofFn_fin_append,left,right,p,q,marginal]
  rw [←eq]
  exact product_lower d (1-d) hd (sub_nonneg.mpr hd1) (by ring) p q

private theorem renewal_bound {d θ : ℝ} (hd : 0≤d) (hd1 : d≤1) (ht : 0≤θ) (ht1 : θ≤1)
    (P Q : Family) (renew : Renewal P Q θ) (n : ℕ) :
    (1-θ)^n * blockInfo d P (n+1) +
      (∑ i : Fin n, θ*(1-θ)^i.val * mutualInfoBits d (1-d) (cut P Q (n+1) (i.val+1))) ≤
      blockInfo d Q (n+1) := by
  let w : Option (Fin n) → ℝ := fun o => o.elim ((1-θ)^n) (fun i => θ*(1-θ)^i.val)
  let f : Option (Fin n) → Raw (n+1) → ℝ := fun o => o.elim (marginal P (n+1)) (fun i => cut P Q (n+1) (i.val+1))
  have wp (i) : 0 ≤ w i := by
    cases i <;> first | exact pow_nonneg (sub_nonneg.mpr ht1) _ | exact mul_nonneg ht (pow_nonneg (sub_nonneg.mpr ht1) _)
  have wt : ∑ i,w i = 1 := by simpa [w,Fintype.sum_option,add_comm] using total_w θ n
  have fp (i x) : 0 ≤ f i x := by cases i <;> first | exact marginal_nonneg _ _ _ | exact mul_nonneg (P _).property.1 (Q _).property.1
  have eq (x : Raw (n+1)) : (∑ i, w i*f i x) = marginal Q (n+1) x := by
    simp only [w,f,Fintype.sum_option,Option.elim_none,Option.elim_some,cut,marginal]
    have e := renew (x 0) (List.ofFn fun i : Fin n => x i.succ)
    let v := x 0 :: List.ofFn fun i : Fin n => x i.succ
    let F (j : ℕ) := θ*(1-θ)^j * mass P (v.take (j+1))*mass Q (v.drop (j+1))
    have sum' := Fin.sum_univ_eq_sum_range F n
    have base := Fin.sum_univ_eq_sum_range F (List.ofFn fun i : Fin n => x i.succ).length
    change mass Q v = (1-θ)^_ * mass P v + (∑ i : Fin (List.ofFn fun i : Fin n => x i.succ).length, F i.val) at e
    rw [base,List.length_ofFn,←sum'] at e
    simpa only [List.ofFn_succ,← mul_assoc,F,v] using e.symm
  have conc := BDC.Sliding.info_concave hd hd1 (n+1) w wp wt f fp
  rw [show (fun x => ∑ i,w i*f i x)=marginal Q (n+1) from funext eq] at conc
  simpa only [Fintype.sum_option,w,f,Option.elim_none,Option.elim_some,blockInfo,add_comm] using conc

private theorem original_lower {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (P : Family) (hp : Stationary P)
    (n : ℕ) (hn : 0<n) : (n:ℝ)*rate d P ≤ blockInfo d P n := by
  cases n with
  | zero => omega
  | succ n =>
    have b : BddBelow (Set.range fun k : ℕ => blockInfo d P (k+1)/(k+1:ℝ)) :=
      ⟨0,fun _ ⟨k,e⟩ => e ▸ div_nonneg
        (mutualInfo_nonneg hd (sub_nonneg.mpr hd1) _ (marginal_nonneg P _) (marginal_total P hp _)) (by positivity)⟩
    have e : rate d P ≤ blockInfo d P (n+1)/(n+1:ℝ) := ciInf_le b n
    simpa only [Nat.cast_succ,mul_comm (rate d P)] using (le_div_iff₀ (by positivity : 0 < (n+1:ℝ))).mp e

private theorem block_floor {d θ e K : ℝ} (hd : 0≤d) (hd1 : d≤1) (ht : 0≤θ) (ht1 : θ≤1)
    (P Q : Family) (hp : Stationary P) (hq : Stationary Q) (renew : Renewal P Q θ) (he : 0 ≤ e)
    (linear : ∀ j : ℕ, cost d (1-d) j ≤ e*j+K) (n : ℕ) :
    (n+1:ℝ)*(rate d P-e) - n*θ*K ≤ blockInfo d Q (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let R := rate d P
    let F := (n+1:ℝ)*(R-e)
    let w := fun i : Fin n => θ*(1-θ)^i.val
    have W (i : Fin n) : 0 ≤ w i := mul_nonneg ht (pow_nonneg (sub_nonneg.mpr ht1) _)
    have A (i : Fin n) :
        F-K*(1+θ*((n:ℝ)-i.val-1)) ≤ mutualInfoBits d (1-d) (cut P Q (n+1) (i.val+1)) := by
      let l := n-(i.val+1)
      have ll : l<n := by dsimp [l]; have := i.isLt; omega
      have total : (i.val+1)+(l+1)=n+1 := by dsimp [l]; have := i.isLt;omega
      have cast : (l:ℝ)+(i.val:ℝ)+1=(n:ℝ) := by exact_mod_cast (show l+i.val+1=n by omega)
      have lower := cut_lower hd hd1 P Q hp hq (i.val+1) (l+1)
      rw [total] at lower
      have small := ih l ll
      have orig := original_lower hd hd1 P hp (i.val+1) (Nat.succ_pos _)
      have fee := linear (i.val+1)
      push_cast at orig fee
      dsimp only [F,R]
      have id : ((n:ℝ)+1)*(rate d P-e) - K*(1+θ*((n:ℝ)-i.val-1)) =
          ((i.val:ℝ)+1)*rate d P + (((l:ℝ)+1)*(rate d P-e)-l*θ*K) -(e*((i.val:ℝ)+1)+K) := by
        rw [←cast];ring
      linarith
    have S := expected_cuts θ n
    have S' : (∑ i : Fin n, w i*(1+θ*((n:ℝ)-i.val-1))) = (n:ℝ)*θ := S
    have wt : (1-θ)^n + ∑ i,w i = 1 := total_w θ n
    have p0 := original_lower hd hd1 P hp (n+1) (Nat.succ_pos n)
    have B : F ≤ blockInfo d P (n+1) := by
      dsimp [F,R];push_cast at p0; nlinarith [mul_nonneg (show (0:ℝ) ≤ n+1 by positivity) he]
    calc
      _ = (1-θ)^n*F + ∑ i : Fin n, w i*(F-K*(1+θ*((n:ℝ)-i.val-1))) := by
        change F - _ = _
        simp_rw [mul_sub (w _) F,mul_left_comm (w _) K]
        rw [sum_sub_distrib, ← Finset.sum_mul Finset.univ w F,
          ← Finset.mul_sum Finset.univ (fun i : Fin n => w i*(1+θ*((n:ℝ)-i.val-1))) K,
          S',←add_sub_assoc,←add_mul,wt,one_mul,mul_comm K]
      _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left B (pow_nonneg (sub_nonneg.mpr ht1) _))
        (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (A i) (W i)))).trans
        (renewal_bound hd hd1 ht ht1 P Q renew n)

/-- For every positive per-site budget, the binomial length entropy exceeds the
linear budget by at most a fixed constant, uniformly over all block lengths. -/
theorem cost_linear {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {e : ℝ} (he : 0<e) :
    ∃ K : ℝ, 0<K ∧ ∀ j : ℕ, cost d (1-d) j ≤ e*j+K := by
  let L := Real.log 2
  have lp : 0<L := Real.log_pos (by norm_num)
  let a := e*L
  have ap : 0<a := mul_pos he lp
  let K := (a+|Real.log a|+Real.log 4+2)/L
  have kp : 0<K := by dsimp only [K];apply div_pos _ lp; positivity
  refine ⟨K,kp,fun j => ?_⟩
  have j0 : 0<(j+1:ℝ) := by positivity
  have lg := Real.log_le_sub_one_of_pos (mul_pos ap j0)
  rw [Real.log_mul ap.ne' j0.ne'] at lg
  have cost := BDC.RunCapacity.cost_upper hd (sub_nonneg.mpr hd1) (show d+(1-d)=1 by ring) j
  apply (mul_le_mul_iff_of_pos_right lp).mp
  have id : (e*(j:ℝ)+K)*L = a*j + (a+|Real.log a|+Real.log 4+2) := by
    dsimp only [a,K];rw [add_mul,div_mul_cancel₀ _ lp.ne'];ring
  rw [id]
  change BDC.IndependentBlocks.cost d (1-d) j * L ≤ _ at cost
  nlinarith [abs_nonneg (Real.log a),neg_le_abs (Real.log a),mul_nonneg ap.le (Nat.cast_nonneg (α:=ℝ) j)]

/-- A uniform modulus for the information-rate loss at small positive reset
probabilities; the tolerance is per raw channel use. -/
theorem approximates {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ {θ : ℝ}, 0<θ → θ<1 → θ<δ →
      ∀ P Q : Family, Stationary P → Stationary Q → Renewal P Q θ → rate d P-ε ≤ rate d Q := by
  let e := ε/2
  have ep : 0<e := half_pos hε
  obtain ⟨K,kp,lin⟩ := cost_linear hd hd1 ep
  refine ⟨e/K,div_pos ep kp,fun {θ} ht ht1 sm P Q hp hq h => ?_⟩
  have price := (lt_div_iff₀ kp).mp sm
  apply le_ciInf;intro n
  apply (le_div_iff₀ (by positivity : 0<(n+1:ℝ))).mpr
  have b := block_floor hd hd1 ht.le ht1.le P Q hp hq h ep.le lin n
  have pen := mul_le_mul_of_nonneg_left price.le (Nat.cast_nonneg (α:=ℝ) n)
  dsimp only [e] at *
  nlinarith

end
end BDC.ResetRate
