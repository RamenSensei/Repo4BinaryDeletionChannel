import BDC.Edits
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! TIT VI.B, relative entropy of the binary choice between the two cores.
We use the continuous extension of x log x at zero, including the endpoint
where all the conditional mass initially belongs to the source core. -/
namespace BDC.EditLogit
open Real Set MeasureTheory intervalIntegral
noncomputable section

def odds (u : ℝ) := log u - log (1-u)
def bits (u : ℝ) := odds u/log 2
def binaryKL (u v : ℝ) :=
  (u*log u - u*log v + (1-u)*log (1-u) - (1-u)*log (1-v))/log 2

theorem convex {z : ℝ} (hz : 0<z) (hz1 : z<1) :
    ConvexOn ℝ (Icc 0 1) (fun u : ℝ => u*odds (z*u)) := by
  let g (x : ℝ) := -log (1-z*x)
  have pos (x : ℝ) (hx : x∈Icc 0 1) : 0<1-z*x := by
    linarith [mul_le_mul_of_nonneg_left hx.2 hz.le]
  have cg : ConvexOn ℝ (Icc 0 1) g := by
    refine ⟨convex_Icc ..,?_⟩
    intro x hx y hy a b ha hb e
    have j := strictConcaveOn_log_Ioi.concaveOn.2 (pos x hx) (pos y hy) ha hb e
    simp only [smul_eq_mul] at j ⊢
    have affine : a*(1-z*x)+b*(1-z*y)=1-z*(a*x+b*y) := by nlinarith only [e]
    rw [affine] at j; dsimp [g]; linarith
  have mg : MonotoneOn g (Icc 0 1) := by
    intro x hx y hy xy
    exact neg_le_neg (log_le_log (pos y hy) (sub_le_sub_left (mul_le_mul_of_nonneg_left xy hz.le) _))
  have g0 (x : ℝ) (hx : x∈Icc 0 1) : 0≤g x :=
    neg_nonneg.mpr (log_nonpos (pos x hx).le (by linarith [mul_nonneg hz.le hx.1]))
  have cv := (convexOn_id (convex_Icc (0:ℝ) 1) (𝕜:=ℝ)).mul cg (fun _ hx => hx.1)
    (fun x hx => g0 x hx) (monotoneOn_id.monovaryOn mg)
  have aff : ConvexOn ℝ (Icc 0 1) (fun x : ℝ => x*log z) := by
    refine ⟨convex_Icc ..,?_⟩
    intro x hx y hy a b ha hb e
    simp only [smul_eq_mul];apply le_of_eq;ring
  have ml := convexOn_mul_log.subset (show Icc (0:ℝ) 1⊆Ici 0 from fun _ hx => hx.1) (convex_Icc ..)
  apply ((ml.add aff).add cv).congr
  intro u hu
  by_cases h : u=0
  · simp [h]
  · change u*log u+u*log z+u*(-log (1-z*u))=u*(log (z*u)-log (1-z*u))
    rw [Real.log_mul hz.ne' h];ring

/-- Jensen on the actual finite mixture, with base-two logits. -/
theorem jensen {I : Type*} [Fintype I] (w u : I→ℝ) (wn : ∀ i,0≤w i) (wt : ∑ i,w i=1)
    (h : ∀ i,u i∈Icc 0 1) {z : ℝ} (p : 0<z) (q : z<1) :
    (∑ i,w i*u i)*bits (z*(∑ i,w i*u i)) ≤ ∑ i,w i*(u i*bits (z*u i)) := by
  have v := (convex p q).map_sum_le (fun i _ => wn i) wt (fun i _ => h i)
  simp only [smul_eq_mul] at v
  have eq (a b : ℝ) : a*bits b=(a*odds b)/log 2 := by unfold bits;ring
  simp only [eq,mul_div_assoc',←Finset.sum_div]
  exact div_le_div_of_nonneg_right v (log_nonneg (by norm_num))

private theorem integrable (u v θ : ℝ) :
    IntervalIntegrable (fun z => u*(bits v-bits (z*u))) volume (1-θ) 1 := by
  by_cases zero : u=0
  · simp [zero]
  have logAffine (f : ℝ→ℝ) (h : ∀ a b,IntervalIntegrable f volume a b) :
      IntervalIntegrable (fun z => f (z*u)) volume (1-θ) 1 := by
    simpa [zero] using (h ((1-θ)*u) (1*u)).comp_mul_right (c:=u)
  have l := logAffine log (fun _ _ => intervalIntegrable_log')
  have r := logAffine (fun x => log (1-x)) (fun a b => by
    simpa using (intervalIntegrable_log' (a:=1-a) (b:=1-b)).comp_sub_left 1)
  exact (intervalIntegrable_const.sub ((l.sub r).div_const (log 2))).const_mul _

/-- The change in the conditional binary KL is the integral in TIT VI.B.
The statement holds at u=0 and u=1. -/
theorem change {u θ : ℝ} (u0 : 0≤u) (u1 : u≤1) (t0 : 0≤θ) (t1 : θ<1) (v : ℝ) :
    binaryKL ((1-θ)*u) v-binaryKL u v =
      ∫ z in (1-θ)..1, u*(bits v-bits (z*u)) := by
  by_cases zero : u=0
  · simp [zero]
  have up : 0<u := u0.lt_of_ne (Ne.symm zero)
  have hD (x : ℝ) (hx : x∈Ioo (1-θ) 1) :
      HasDerivAt (fun z => -binaryKL (z*u) v) (u*(bits v-bits (x*u))) x := by
    have xp : 0<x := by linarith [hx.1]
    have pos : 0<x*u := mul_pos xp up
    have small : x*u<1 := (mul_lt_mul_of_pos_right hx.2 up).trans_le (by simpa using u1)
    have hd := (hasDerivAt_id x).mul_const u
    have hd' := (hasDerivAt_const x (1:ℝ)).sub hd
    have l := (hasDerivAt_mul_log pos.ne').comp x hd
    have r := (hasDerivAt_mul_log (sub_pos.mpr small).ne').comp x hd'
    have der := (((((l.sub (hd.mul_const (log v))).add r).sub (hd'.mul_const (log (1-v)))).div_const (log 2)).neg)
    apply der.congr_deriv
    dsimp [bits,odds]
    ring
  have C : Continuous (fun z : ℝ => -binaryKL (z*u) v) := by
    have l := continuous_mul_log.comp (continuous_id.mul_const u)
    have r := continuous_mul_log.comp (continuous_const.sub (continuous_id.mul_const u) (f:=fun _ : ℝ => (1:ℝ)))
    change Continuous (fun z : ℝ => -((z*u*log (z*u)-z*u*log v+(1-z*u)*log (1-z*u)-(1-z*u)*log (1-v))/log 2))
    exact ((((l.sub ((continuous_id.mul_const u).mul_const _)).add r).sub ((continuous_const.sub (continuous_id.mul_const u)).mul_const _)).div_const _).neg
  have f := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : 1-θ≤1) C.continuousOn hD (integrable u v θ)
  rw [f];simp;ring

/-- The uniform logit increment, including very small target mass 1−u. -/
theorem increment {u z ε : ℝ} (up : 0<u) (u1 : u<1) (ep : 0≤ε) (e1 : ε<1)
    (z0 : 1-ε≤z) (z1 : z≤1) (cap : (1-z)*u≤ε*(1-u)) :
    bits u-bits (z*u) ≤ log ((1+ε)/(1-ε))/log 2 := by
  have zp : 0<z := by linarith
  have v := sub_pos.mpr u1
  have w : 0<1-z*u := sub_pos.mpr ((mul_le_mul_of_nonneg_right z1 up.le).trans_lt (by simpa using u1))
  have ee : 0<1-ε := by linarith
  have ep' : 0<1+ε := by linarith
  have step : (1-z*u)/(1-u) ≤ 1+ε :=
    (div_le_iff₀ v).mpr (by nlinarith only [cap])
  have ratio : ((1-z*u)/(1-u))/z ≤ (1+ε)/(1-ε) :=
    div_le_div₀ ep'.le step ee z0
  have logs := log_le_log (div_pos (div_pos w v) zp) ratio
  rw [Real.log_div (div_pos w v).ne' zp.ne',Real.log_div w.ne' v.ne'] at logs
  unfold bits odds
  rw [←sub_div,Real.log_mul zp.ne' up.ne']
  exact div_le_div_of_nonneg_right (by linarith) (log_nonneg (by norm_num))

/-- The exterior-weighted binary KL change in TIT VI.B, in bits. The weights
are conditional on membership in the union of the two cores; multiplying by
that union's mass restores the raw expected increment. -/
theorem conditional_change {I : Type*} [Fintype I] (w u v : I→ℝ) (wn : ∀ i,0≤w i)
    (wt : ∑ i,w i=1) (ui : ∀ i,u i∈Set.Icc 0 1) {m C θ ε : ℝ}
    (avg : ∑ i,w i*u i=m) (mp : 0<m) (m1 : m<1)
    (od : ∀ i,bits (v i)-bits m ≤ C) (t0 : 0≤θ) (te : θ≤ε)
    (e1 : ε<1) (cap : θ*m≤ε*(1-m)) :
    ∑ i,w i*(binaryKL ((1-θ)*u i) (v i)-binaryKL (u i) (v i)) ≤
      θ*m*(C+log ((1+ε)/(1-ε))/log 2) := by
  let L := log ((1+ε)/(1-ε))/log 2
  let f (i : I) (z : ℝ) := w i*(u i*(bits (v i)-bits (z*u i)))
  have int (i : I) : IntervalIntegrable (f i) volume (1-θ) 1 := (integrable _ _ _).const_mul _
  have bound (z : ℝ) (hz : z∈Set.Ioo (1-θ) 1) : ∑ i,f i z ≤ m*(C+L) := by
    have zp : 0<z := by linarith [hz.1]
    have close := jensen w u wn wt ui zp hz.2
    rw [avg] at close
    have inc := increment mp m1 (t0.trans te) e1 (by linarith [hz.1]) hz.2.le
      ((mul_le_mul_of_nonneg_right (by linarith [hz.1] : 1-z≤θ) mp.le).trans cap)
    have term (i : I) : f i z ≤ w i*u i*(C+bits m)-w i*(u i*bits (z*u i)) := by
      dsimp [f]
      nlinarith only [mul_le_mul_of_nonneg_left (od i) (mul_nonneg (wn i) (ui i).1)]
    have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => term i)
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,avg] at total
    dsimp [L];nlinarith only [total,close,mul_le_mul_of_nonneg_left inc mp.le]
  have hi : IntervalIntegrable (fun z => ∑ i,f i z) volume (1-θ) 1 := by
    have eq : (∑ i,f i)=(fun z => ∑ i,f i z) := funext (fun z => Finset.sum_apply z Finset.univ f)
    rw [←eq];exact IntervalIntegrable.sum Finset.univ (fun i _ => int i)
  have ae : (fun z => ∑ i,f i z) ≤ᵐ[volume.restrict (Set.Icc (1-θ) 1)] (fun _ => m*(C+L)) := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ:=volume) (a:=1-θ) (b:=1)).symm]
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall bound)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : 1-θ≤1) hi intervalIntegrable_const ae
  rw [intervalIntegral.integral_finsetSum (fun i _ => int i),intervalIntegral.integral_const] at mono
  have term (i : I) : ∫ z in (1-θ)..1,f i z =
      w i*(binaryKL ((1-θ)*u i) (v i)-binaryKL (u i) (v i)) := by
    rw [change (ui i).1 (ui i).2 t0 (te.trans_lt e1)]
    exact intervalIntegral.integral_const_mul .. 
  simp only [term,smul_eq_mul] at mono
  dsimp only [L] at mono
  linarith only [mono]

end
end BDC.EditLogit
