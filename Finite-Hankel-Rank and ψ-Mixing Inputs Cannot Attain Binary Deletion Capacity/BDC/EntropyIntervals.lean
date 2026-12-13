import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Rational, outward enclosures for individual Shannon entropy summands.
Only rational arithmetic enters the finite certificate. The bridge to the
real logarithm follows from its absolutely bounded odd-power expansion. -/
namespace BDC.EntropyIntervals

def l2 : ℚ := 6931471803/10000000000
def u2 : ℚ := 6931471808/10000000000

theorem ln_two : (l2:ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (u2:ℝ) := by
  constructor
  · have eq : (l2:ℝ)=0.6931471803 := by norm_num [l2]
    rw [eq]; exact Real.log_two_gt_d9.le
  · have eq : (u2:ℝ)=0.6931471808 := by norm_num [u2]
    rw [eq]; exact Real.log_two_lt_d9.le

def poly {R : Type*} [Field R] (y : R) : R :=
  let t := (y-1)/(y+1)
  2 * (t + t^3/3 + t^5/5 + t^7/7)

private theorem unit_log {y : ℝ} (h1 : 1≤y) (h2 : y≤2) :
    poly y ≤ Real.log y ∧ Real.log y ≤ poly y + 1/8000 := by
  let t := (y-1)/(y+1)
  have dp : 0<y+1 := by linarith
  have t0 : 0≤t := div_nonneg (by linarith) dp.le
  have t3 : t≤1/3 := (div_le_iff₀ dp).mpr (by linarith)
  have t1 : t<1 := by linarith
  have rev : (1+t)/(1-t)=y := by
    apply (div_eq_iff (by linarith : 1-t ≠ 0)).mpr
    dsimp [t];field_simp;ring
  have lower := Real.sum_range_le_log_div t0 t1 4
  have upper := Real.log_div_le_sum_range_add t0 t1 4
  rw [rev] at lower upper
  have ep : t^9 ≤ (1/3:ℝ)^9 := pow_le_pow_left₀ t0 t3 9
  have ep2 : t^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ t0 t3 2
  have guard : t^9/(1-t^2) ≤ 1/16000 := by
    apply (div_le_iff₀ (by nlinarith : 0<1-t^2)).mpr
    nlinarith only [ep,ep2]
  norm_num [Finset.sum_range_succ] at lower upper
  change 2*(t+t^3/3+t^5/5+t^7/7)≤_ ∧ _≤2*(t+t^3/3+t^5/5+t^7/7)+_
  constructor <;> linarith

private theorem real_poly (y : ℚ) : ((poly y : ℚ):ℝ) = poly (y:ℝ) := by
  unfold poly; push_cast; rfl

/-- Select a dyadic scale; each use checks that the scaled value is in [1,2]. -/
def shift (x : ℚ) : ℕ :=
  let m := x.den.log2 - x.num.natAbs.log2
  if (2:ℚ)^m*x < 1 then m+1 else m

def scaled (x : ℚ) : ℚ := (2:ℚ)^shift x*x

def low (l u : ℚ) : ℚ :=
  if 0<l ∧ 1≤scaled u ∧ scaled u≤2 then max 0 (l*(shift u*l2-poly (scaled u)-1/8000)) else 0

def high (l u : ℚ) : ℚ :=
  if 0<l ∧ 1≤scaled l ∧ scaled l≤2 then u*(shift l*u2-poly (scaled l))
  else 32*u+1/(2:ℚ)^32

private theorem scale_log {v : ℚ} (pv : 0<(v:ℝ)) :
    Real.log (scaled v:ℝ) = (shift v:ℝ)*Real.log 2+Real.log (v:ℝ) := by
  simp only [scaled,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
    Real.log_mul (pow_pos (by norm_num : (0:ℝ)<2) _).ne' pv.ne',Real.log_pow]

private theorem fallback {x : ℝ} (hx : 0≤x) :
    Real.negMulLog x ≤ 32*x+1/(2:ℝ)^32 := by
  rcases hx.eq_or_lt with he|hp
  · simp [←he]
  let q := 1/(2:ℝ)^32
  have qp : 0<q := by dsimp [q];positivity
  have v := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos qp hp)) hx
  simp only [Real.log_div qp.ne' hp.ne',sub_mul,div_mul_cancel₀ _ hp.ne',one_mul] at v
  have lq : Real.log q = -(32*Real.log 2) := by simp [q,Real.log_pow]
  rw [lq] at v
  have le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  change -(x)*Real.log x ≤ _
  dsimp [q] at v
  nlinarith [mul_le_mul_of_nonneg_right le hx]

theorem enclose (l u : ℚ) {x : ℝ} (hx : 0≤x) (hx1 : x≤1)
    (lo : (l:ℝ)≤x) (hi : x≤(u:ℝ)) :
    (low l u : ℝ) ≤ Real.negMulLog x ∧ Real.negMulLog x ≤ (high l u : ℝ) := by
  have hn := Real.negMulLog_nonneg hx hx1
  constructor
  · unfold low
    split
    · rename_i h
      have lp : 0<(l:ℝ) := by exact_mod_cast h.1
      have xp := lp.trans_le lo
      have up := xp.trans_le hi
      have ul := (unit_log (by exact_mod_cast h.2.1 : (1:ℝ)≤(scaled u:ℝ)) (by exact_mod_cast h.2.2)).2
      rw [scale_log up,←real_poly] at ul
      have log_le := Real.log_le_log xp hi
      have lnle := mul_le_mul_of_nonneg_left ln_two.1 (Nat.cast_nonneg (shift u):0≤(shift u:ℝ))
      have lower : (shift u:ℝ)*(l2:ℝ)-((poly (scaled u):ℚ):ℝ)-1/8000≤ -Real.log x := by linarith
      push_cast
      apply max_le hn
      change _ ≤ -x*Real.log x
      calc
        _ ≤ (l:ℝ)*(-Real.log x) := mul_le_mul_of_nonneg_left lower lp.le
        _ ≤ x*(-Real.log x) := mul_le_mul_of_nonneg_right lo (neg_nonneg.mpr (Real.log_nonpos hx hx1))
        _ = _ := by ring
    · exact_mod_cast hn
  · unfold high
    split
    · rename_i h
      have lp : 0<(l:ℝ) := by exact_mod_cast h.1
      have lb := (unit_log (by exact_mod_cast h.2.1 : (1:ℝ)≤(scaled l:ℝ)) (by exact_mod_cast h.2.2)).1
      rw [scale_log lp,←real_poly] at lb
      have logle := Real.log_le_log lp lo
      have lnle := mul_le_mul_of_nonneg_left ln_two.2 (Nat.cast_nonneg (shift l):0≤(shift l:ℝ))
      have up : -Real.log x ≤ (shift l:ℝ)*(u2:ℝ)-((poly (scaled l):ℚ):ℝ) := by linarith
      push_cast
      calc
        _ = x*(-Real.log x) := by unfold Real.negMulLog; ring
        _ ≤ x*((shift l:ℝ)*(u2:ℝ)-((poly (scaled l):ℚ):ℝ)) := mul_le_mul_of_nonneg_left up hx
        _ ≤ _ := mul_le_mul_of_nonneg_right hi ((neg_nonneg.mpr (Real.log_nonpos hx hx1)).trans up)
    · push_cast
      exact (fallback hx).trans (by linarith only [hi])

end BDC.EntropyIntervals
