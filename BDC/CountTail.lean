import BDC.MaskWindow

/-! Survivor counts and the initial and gap errors of the unphased estimator. -/
namespace BDC.CountTail
open BDC.Channel BDC.MaskWindow BDC.Probe BDC.Cuts

private theorem centered_sum (d r sign δ : ℝ) (n : Nat) (f : ℝ → ℝ) :
    sumLaw d r (fun _ y => sign*(y.length-r)-δ) (List.replicate n [false]) f =
      countExpect d r n (fun k => f (sign*((k:ℝ)-r*n)-δ*n)) := by
  induction n generalizing f with
  | zero => simp [sumLaw,countExpect]
  | succ n ih =>
    simp only [List.replicate_succ,sumLaw,expect, List.length_cons,List.length_nil,
      Nat.cast_zero,Nat.cast_add_one,countExpect,ih]
    congr 2
    · congr 1; funext k; congr 1; ring
    · congr 1; funext k; congr 1; ring

private theorem count_mono {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (n : Nat)
    (f g : Nat → ℝ) (h : ∀ k, f k ≤ g k) : countExpect d r n f ≤ countExpect d r n g := by
  simpa only [expect_length,List.length_replicate] using expect_mono d r hd hr (List.replicate n false)
    (fun y => f y.length) (fun y => g y.length) (fun y => h y.length)

/-- Bernoulli survivor-count concentration, with the same constants for all n.
Both signed deviations are realized by the actual one-site deletion rows. -/
theorem count_tail {d r δ : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (h1 : d+r=1) (hδ : 0<δ) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧ ∀ n : Nat, countExpect d r n
      (fun k => if δ*n ≤ |(k:ℝ)-r*n| then 1 else 0) ≤ 2*ρ^n := by
  obtain ⟨M,hm,hm1,bd⟩ := conditional_mask_concentration (L:=2+δ) hd hr h1 hδ (by linarith)
  refine ⟨max M (1/2),lt_max_of_lt_right (by norm_num),max_lt hm1 (by norm_num),?_⟩
  intro n
  let pos := fun k : Nat => if 0 ≤ (1:ℝ)*((k:ℝ)-r*n)-δ*n then (1:ℝ) else 0
  let neg := fun k : Nat => if 0 ≤ (-1:ℝ)*((k:ℝ)-r*n)-δ*n then (1:ℝ) else 0
  have one (sign : ℝ) (hs : sign=1 ∨ sign= -1) :
      countExpect d r n (fun k => if 0 ≤ sign*((k:ℝ)-r*n)-δ*n then 1 else 0) ≤ M^n := by
    let Z := fun (_ : Word) (y : Word) => sign*(y.length-r)-δ
    have H := bd Z (List.replicate n [false]) (fun x hx => by
      obtain rfl := List.eq_of_mem_replicate hx
      simp only [Z,expect,List.length_nil,List.length_cons,Nat.cast_zero]
      rw [show d=1-r by linarith]; ring) (fun x hx y hy => by
      obtain rfl := List.eq_of_mem_replicate hx
      have hylen : (y.length:ℝ) ≤ 1 := by exact_mod_cast hy.length_le
      have hyn : 0 ≤ (y.length:ℝ) := Nat.cast_nonneg _
      rcases hs with rfl|rfl <;> dsimp [Z] <;> rw [abs_le] <;> constructor <;> linarith)
    simpa only [Z,centered_sum,List.length_replicate] using H
  have hpos : countExpect d r n pos ≤ M^n := one 1 (Or.inl rfl)
  have hneg : countExpect d r n neg ≤ M^n := one (-1) (Or.inr rfl)
  have both := countExpect_linear d r 1 1 n pos neg
  simp only [one_mul] at both
  refine (count_mono hd hr n _ (fun k => pos k + neg k) (fun k => ?_)).trans ?_
  · dsimp [pos,neg]; split_ifs <;> norm_num
    rename_i hab _ _
    rw [le_abs] at hab; rcases hab with h|h <;> linarith
  · rw [both]; have hp := pow_le_pow_left₀ hm (le_max_left M (1/2)) n; linarith


theorem center_in_range {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (t : Nat) :
    initialCenter r t ≤ t := by
  have hh := Nat.floor_le (show 0 ≤ r*t+1/2 by positivity)
  have ht := mul_le_mul_of_nonneg_right hr1 (Nat.cast_nonneg (α:=ℝ) t)
  by_contra! h
  have up : (t:ℝ)+1 ≤ (initialCenter r t:ℝ) := by exact_mod_cast h
  dsimp [initialCenter] at up; linarith

private theorem coarse_wrong {r : ℝ} (hr : 0 ≤ r) (t k : Nat)
    (h : ¬Close (initialCenter r t) k (initialRadius r t)) :
    r/200*t ≤ |(k:ℝ)-r*t| := by
  have hl := Nat.floor_le (show 0 ≤ r*t+1/2 by positivity)
  have hu := Nat.lt_floor_add_one (r*t+1/2)
  have rbound := Nat.lt_floor_add_one (r*t/100)
  have rpos : 0 ≤ (initialRadius r t:ℝ) := Nat.cast_nonneg _
  change r*t/100 < (initialRadius r t:ℝ)+1 at rbound
  change (initialCenter r t:ℝ) ≤ _ at hl
  change _ < (initialCenter r t:ℝ)+1 at hu
  unfold Close at h
  rw [not_and_or] at h
  rw [le_abs]
  rcases h with h | h
  · have hh : k+initialRadius r t+1 ≤ initialCenter r t := by omega
    have := (by exact_mod_cast hh :
      (k:ℝ)+(initialRadius r t:ℝ)+1 ≤ (initialCenter r t:ℝ))
    right; linarith
  · have hh : initialCenter r t+initialRadius r t+1 ≤ k := by omega
    have := (by exact_mod_cast hh :
      (initialCenter r t:ℝ)+(initialRadius r t:ℝ)+1 ≤ (k:ℝ))
    left; linarith

private theorem gap_wrong {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (J k : Nat) (hj : 0<J)
    (h : ¬(8*k ≤ (gapOfReal (r*gapSites r J) (by positivity)).lo + J ∧
        (gapOfReal (r*gapSites r J) (by positivity)).hi ≤ 8*k+J)) :
    r/200*gapSites r J ≤ |(k:ℝ)-r*gapSites r J| := by
  change ¬(8*k ≤ ⌊8*(r*gapSites r J)⌋₊+J ∧ ⌈8*(r*gapSites r J)⌉₊ ≤ 8*k+J) at h
  have up := (expected_gap hr hr1 J).2
  have jp : (1:ℝ) ≤ J := by exact_mod_cast hj
  rw [not_and_or] at h
  rw [le_abs]
  rcases h with h | h
  · have hh : ⌊8*(r*gapSites r J)⌋₊+J+1 ≤ 8*k := by omega
    have cc : (⌊8*(r*gapSites r J)⌋₊:ℝ)+J+1 ≤ 8*k := by exact_mod_cast hh
    have := Nat.lt_floor_add_one (8*(r*gapSites r J))
    left; linarith
  · rw [Nat.ceil_le] at h
    push_cast at h; right; linarith

open BDC.Cylinders (Stationary Family)
open BDC.Source BDC.Rate BDC.Information BDC.Localization

private noncomputable def I (p : Prop) : ℝ := @ite ℝ p (Classical.propDecidable _) 1 0

set_option maxHeartbeats 900000 in
/-- Uniform coarse-center and per-stage drift probabilities on the actual
raw-window/mask space. The second exponent is the search radius J. -/
theorem localization_counts {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (h1 : d+r=1)
    (P : Family) (hP : Stationary P) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧ ∀ (n t : Nat) (ht : t ≤ n),
      (mass (maskLaw (marginal P n) d r)
        (fun z => ¬Close (initialCenter r t) (cnt (sites z.1 z.2) t) (initialRadius r t)) ≤ 2*ρ^t) ∧
      ∀ J : Nat, 0 < J → J ≤ initialRadius r t →
        mass (maskLaw (marginal P n) d r) (fun z =>
          let k := cnt (sites z.1 z.2) t - cnt (sites z.1 z.2) (endRaw r t J)
          let g := gapOfReal (r*gapSites r J) (by positivity)
          ¬(8*k ≤ g.lo + J ∧ g.hi ≤ 8*k+J)) ≤ 2*ρ^J := by
  classical
  have hr1 : r ≤ 1 := by linarith
  obtain ⟨ρ,hρ,hu,bd⟩ := count_tail hd hr.le h1 (show 0 < r/200 by positivity)
  refine ⟨ρ,hρ,hu,fun n t ht => ⟨?_,?_⟩⟩
  · rw [event_mass d r P (fun s => ¬Close (initialCenter r t) (cnt s t) (initialRadius r t))]
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ht
    change E d r P (t+b) (fun s => (fun u => I (¬Close (initialCenter r t)
      (trace u).length (initialRadius r t))) (s.take t)) ≤ _
    rw [E_take d r h1 P hP t b (fun u => I (¬Close (initialCenter r t) (trace u).length (initialRadius r t))),
      E_length d r P hP t (fun k => I (¬Close (initialCenter r t) k (initialRadius r t)))]
    exact (count_mono hd hr.le _ _ _ (fun k => by
      by_cases h : ¬Close (initialCenter r t) k (initialRadius r t)
      · rw [I,if_pos h,if_pos (coarse_wrong hr.le t k h)]
      · rw [I,if_neg h]; split <;> norm_num)).trans (bd t)
  · intro J hj hJ
    have fit : gapSites r J ≤ t := by have := probe_fits hr hr1 t 0 J hJ hj; omega
    have split : endRaw r t J+gapSites r J=t := by dsimp [endRaw]; omega
    let bad := fun k : Nat => ¬(8*k ≤ (gapOfReal (r*gapSites r J) (by positivity)).lo+J ∧
        (gapOfReal (r*gapSites r J) (by positivity)).hi ≤ 8*k+J)
    have copy (s : Sites) :
        cnt s t - cnt s (endRaw r t J) = (trace ((s.drop (endRaw r t J)).take (gapSites r J))).length := by
      have eq := count_append s (endRaw r t J) (gapSites r J)
      rw [split] at eq; omega
    rw [event_mass d r P (fun s => bad (cnt s t - cnt s (endRaw r t J)))]
    change E d r P n (fun s => I (bad (cnt s t-cnt s (endRaw r t J)))) ≤ _
    simp only [copy]
    rw [subwindow d r h1 P hP n (endRaw r t J) (gapSites r J) (split.le.trans ht)
      (fun s => I (bad (trace s).length)),E_length d r P hP _ (fun k => I (bad k))]
    have gj : J ≤ gapSites r J := by
      have hh := (expected_gap hr hr1 J).1
      have := mul_le_mul_of_nonneg_right hr1 (Nat.cast_nonneg (α:=ℝ) (gapSites r J))
      exact_mod_cast (show (J:ℝ) ≤ gapSites r J by linarith [Nat.cast_nonneg (α:=ℝ) J])
    exact (count_mono hd hr.le _ _ _ (fun k => by
      by_cases h : bad k
      · rw [I,if_pos h,if_pos (gap_wrong hr hr1 J k hj h)]
      · rw [I,if_neg h]; split <;> norm_num)).trans
      ((bd _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hu.le gj) (by norm_num)))

end BDC.CountTail
