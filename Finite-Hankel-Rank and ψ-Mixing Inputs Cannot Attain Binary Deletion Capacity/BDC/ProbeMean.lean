import BDC.Probe
import BDC.BlockLimit

/-! TIT V.1, the existence of positive-mean probes in the unphased case.
The finite-window estimate uses the uniform mixture of the n+1 fixed-length
cylinder laws. It suffices for the required O(log n) overhead. -/
namespace BDC.Probe
open BDC.Channel BDC.Information BDC.Source BDC.Rate
open BDC.Cylinders (Stationary Family)
open Filter Set
open scoped Topology

private theorem sumWords_sub (n : Nat) (f g : Word → ℝ) :
    sumWords n (fun y => f y - g y) = sumWords n f - sumWords n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [sumWords, ih]; ring

private theorem sumWords_mono (n : Nat) (f g : Word → ℝ) (h : ∀ y, f y ≤ g y) :
    sumWords n f ≤ sumWords n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    exact add_le_add (add_le_add (h []) (ih _ _ (fun y => h (false::y)))) (ih _ _ (fun y => h (true::y)))

private theorem sumWords_scale (n : Nat) (f : Word → ℝ) (a : ℝ) :
    sumWords n (fun y => f y * a) = sumWords n f * a := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sumWords, ih]; ring

private theorem sumWords_cylinders (n : Nat) (Q : Word → ℝ)
    (hQ : ∀ p : Word, Q (p++[false])+Q (p++[true])=Q p) (p : Word) :
    sumWords n (fun y => Q (p++y)) = (n+1:ℝ)*Q p := by
  induction n generalizing p with
  | zero => simp [sumWords]
  | succ n ih =>
    have step (b : Bool) : sumWords n (fun y => Q (p++b::y)) = (n+1:ℝ)*Q (p++[b]) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih (p++[b])
    simp only [sumWords, List.append_nil, step, Nat.cast_add, Nat.cast_one]
    rw [add_assoc, ← mul_add, hQ]; ring

private theorem entropy_tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * (Real.log a - Real.log b) := by
  rcases ha.eq_or_lt with he | hp
  · rw [← he]; linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos hb hp)
  rw [Real.log_div hb.ne' hp.ne'] at hh
  have h := mul_le_mul_of_nonneg_right hh ha
  simp only [sub_mul, div_mul_cancel₀ _ hp.ne', one_mul] at h
  linarith

private theorem m_total {d r : ℝ} (hdr : d+r=1) {n : Nat} (p : Raw n → ℝ)
    (ht : ∑ x, p x = 1) : sumWords n (outputMass d r p) = 1 := by
  simpa only [mul_one, expect_const _ _ hdr, ht] using sum_outputMass_mul d r p (fun _ => 1)

private theorem exp_sub (d r : ℝ) (x : Word) (f g : Word → ℝ) :
    expect d r x (fun y => f y - g y) = expect d r x f - expect d r x g := by
  induction x generalizing f g with
  | nil => rfl
  | cons b x ih => simp only [expect,ih]; ring

/-- Average short-row predictor (nats) is bounded below by the true unmarked
mutual information in nats minus log(n+1), uniformly over all input laws. -/
theorem predictor_mean_lower {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (hdr : d+r=1)
    (n : Nat) (p : Raw n → ℝ) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1)
    (Q : Word → ℝ) (hq : ∀ y, 0 < Q y) (h0 : Q [] = 1)
    (hcons : ∀ p : Word, Q (p++[false])+Q (p++[true])=Q p) :
    mutualInfoBits d r p * Real.log 2 - Real.log (n+1:ℝ) ≤
      ∑ x, p x * predictor d r Q (List.ofFn x) := by
  let m := outputMass d r p
  let N := (n+1:ℝ)
  let q := fun y => Q y / N
  have hn : 0 < N := by dsimp [N]; positivity
  have qtot : sumWords n q = 1 := by
    change sumWords n (fun y => Q y / N) = _
    simp only [div_eq_mul_inv, sumWords_scale]
    have h := sumWords_cylinders n Q hcons []
    simp only [List.nil_append, h0, mul_one] at h
    rw [h]; exact mul_inv_cancel₀ hn.ne'
  have mpos (y : Word) : 0 ≤ m y := Finset.sum_nonneg (fun x _ => mul_nonneg (hp x) (row_nonneg d r hd hr _ _))
  have pos : 0 ≤ sumWords n (fun y => m y * (Real.log (m y) - Real.log (q y))) := by
    have := sumWords_mono n _ _ (fun y => entropy_tangent (mpos y) (div_pos (hq y) hn))
    rw [sumWords_sub, qtot, m_total hdr p ht] at this
    simpa using this
  have logq (y : Word) : Real.log (q y) = Real.log (Q y) - Real.log N := Real.log_div (hq y).ne' hn.ne'
  have nl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have mi : mutualInfoBits d r p * Real.log 2 =
      ∑ x, p x * expect d r (List.ofFn x) (fun y => Real.log (row d r (List.ofFn x) y) - Real.log (m y)) := by
    rw [mutualInfoBits_eq_expectedLogRatio]
    unfold expectedLogRatio
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_assoc, ← expect_mul_right]
    congr 1
    apply congrArg (expect d r _)
    funext y
    simp [bits,m,sub_mul,div_mul_cancel₀ _ nl]
  have mixed := sum_outputMass_mul d r p (fun y => Real.log (m y) - Real.log (q y))
  change 0 ≤ sumWords n (fun y => outputMass d r p y * _) at pos
  rw [mixed] at pos
  have per (x : Raw n) : expect d r (List.ofFn x) (fun y => Real.log (m y) - Real.log (q y)) =
      predictor d r Q (List.ofFn x) -
      expect d r (List.ofFn x) (fun y => Real.log (row d r (List.ofFn x) y) - Real.log (m y)) + Real.log N := by
    simp only [predictor, logScore, logq, exp_sub, expect_const _ _ hdr]
    ring
  simp only [per, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ht, one_mul] at pos
  rw [mi]
  dsimp only [N] at pos
  linarith

/-- For a stationary positive-rate source the actual fixed-length predictor
means can exceed any fixed threshold. No claim is made here about phase laws. -/
theorem large_probe_mean {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (P : Family) (hP : Stationary P)
    (hR : 0 < rate d P) (Q : Word → ℝ) (hq : ∀ y, 0 < Q y) (h0 : Q [] = 1)
    (hcons : ∀ p : Word, Q (p++[false])+Q (p++[true])=Q p) (D : ℝ) :
    ∃ n : Nat, 0 < n ∧ D < ∑ x, marginal P n x * predictor d (1-d) Q (List.ofFn x) := by
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let b := rate d P * L / 4
  have hb : 0 < b := by dsimp [b]; positivity
  have logbd := Real.isLittleO_log_id_atTop.bound hb
  have hr := (blockInfo_tends_rate hd hd1 P hP).eventually_const_lt (show rate d P / 2 < rate d P by linarith)
  have toInf : Tendsto (fun n : Nat => (n:ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ)))
  have lg := toInf.eventually logbd
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((D+b)/b + 1)
  have freq : ∀ᶠ n : Nat in atTop, 0 < n ∧ D < ∑ x, marginal P n x * predictor d (1-d) Q (List.ofFn x) := by
    filter_upwards [hr,lg,big,eventually_gt_atTop 0] with n hn hlog hn' hpos
    have npos : (0:ℝ)<n := by exact_mod_cast hpos
    change rate d P / 2 < blockInfo d P n / n at hn
    have hmi := mul_lt_mul_of_pos_right ((lt_div_iff₀ npos).mp hn) hL
    have logn : 0 ≤ Real.log (n+1:ℝ) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    simp only [Real.norm_eq_abs, abs_of_nonneg logn, id_eq, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)] at hlog
    have hnb : D+b < n*b := by
      have hh : (D+b)/b < (n:ℝ) := by linarith
      exact (div_lt_iff₀ hb).mp hh
    have hbound := predictor_mean_lower hd (sub_nonneg.mpr hd1) (by ring) n _ (marginal_nonneg P n)
      (marginal_total P hP n) Q hq h0 hcons
    change blockInfo d P n * L - Real.log (n+1:ℝ) ≤ _ at hbound
    refine ⟨hpos,lt_of_lt_of_le ?_ hbound⟩
    dsimp [b] at hnb hlog
    nlinarith
  exact freq.exists

end BDC.Probe
