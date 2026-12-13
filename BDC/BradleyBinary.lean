import BDC.BradleyAverage
import BDC.BradleyExtrema
import BDC.BufferedWindows
import BDC.EmpiricalWindows
import BDC.ExteriorCoefficient

/-! The binary stationary specialization of Bradley's single-gap criterion
mentioned after TIT Corollary 1. Nest a fixed pair of inner cylinders inside
an increasingly distant outer pair. The two empirical averages have errors
uniformly proportional to the product of the *outer* word probabilities. -/
namespace BDC.BradleyBinary

open BDC.Cylinders BDC.Source BDC.Information BDC.BufferedWindows BDC.EmpiricalWindows
open BDC.BradleyAverage BDC.BradleyExtrema BDC.TwoSided MeasureTheory Filter Finset
open scoped Topology
noncomputable section

private def hit {n : ℕ} (a : Word) (t : ℕ) (x : Raw n) : ℝ :=
  if matchesWord x t a then 1 else 0

private theorem factor {X Y : Type*} [Fintype X] [Fintype Y] (p F : X → ℝ) (q H : Y → ℝ) :
    (∑ x,∑ y,p x*q y*(F x*H y)) = (∑ x,p x*F x)*(∑ y,q y*H y) := by
  rw [sum_mul]
  apply sum_congr rfl;intro x _;rw [mul_sum]
  exact sum_congr rfl fun y _ => by ring

private theorem hit_one {n} (p : Raw n → ℝ) (a : Word) (i : ℕ) (x) :
    p x * hit a i x = if matchesWord x i a then p x else 0 := by
  unfold hit; by_cases h : matchesWord x i a <;> simp [h]

private theorem hit_two {n} (p : Raw n → ℝ) (a b : Word) (i j : ℕ) (x) :
    p x * (hit a i x * hit b j x) = if matchesWord x i a ∧ matchesWord x j b then p x else 0 := by
  unfold hit
  by_cases h : matchesWord x i a <;> by_cases k : matchesWord x j b <;> simp [h,k]

private theorem translated {w L : ℕ} (t : Fin L) (x : Raw (L+w)) (j : ℕ) (a : Word)
    (room : j+a.length≤w) : hit a j (window t x) = hit a (t.val+j) x := by
  have h : matchesWord (window t x) j a ↔ matchesWord x (t.val+j) a := matches_window t x j a room
  by_cases yes : matchesWord x (t.val+j) a
  · simp [hit,yes,h.mpr yes]
  · simp [hit,yes,mt h.mp yes]

/-- Every fixed ratio, multiplied by all sufficiently distant exterior ratios,
lies within any prescribed tolerance of the original comparison interval. -/
private theorem stable (μ : ProbabilityMeasure Path) (pres : MeasurePreserving shift μ μ)
    {g : ℕ} {c C : ℝ} (hc : 0<c) (hC : c≤C)
    (boundsP : ProductBounds (PathResults.law μ) g c C)
    (a b : Word) (k : ℕ) (kg : g≤k)
    (abpos : 0<mass (PathResults.law μ) a*mass (PathResults.law μ) b) (δ : ℝ) (dp : 0<δ) :
    ∃ G, ∀ z ∈ ratios (PathResults.law μ) G,
      c-δ ≤ z*ratio (PathResults.law μ) k a b ∧ z*ratio (PathResults.law μ) k a b ≤ C+δ := by
  let P := PathResults.law μ
  have st := PathResults.stationary μ pres
  have cmpμ := (Exterior.product_iff μ P (PathResults.all_marginals μ pres) g c C).mp boundsP
  let w := a.length+k+b.length
  let F : Raw w → ℝ := hit a 0
  let H : Raw w → ℝ := hit b (a.length+k)
  let pairF (x y : Raw w) := F x*H y
  let sameF (x : Raw w) := F x*H x
  let p := marginal P w
  have ha := fixed_window μ pres k a b
  have m1 : (∑ x,p x*sameF x) = joint P k a b := by
    simpa only [p,P,sameF,F,H,hit_two] using ha.2.2
  have m2 : (∑ x,∑ y,p x*p y*pairF x y) = mass P a*mass P b := by
    rw [show (∑ x,∑ y,p x*p y*pairF x y) = _ from factor p F p H]
    simp only [F,H,hit_one]
    rw [ha.1,ha.2.1]
  let a0 := mass P a*mass P b
  let j0 := joint P k a b
  let D := C^2
  have Dp : 0<D := sq_pos_of_pos (hc.trans_le hC)
  let K := (1+C)*D/a0
  have Kp : 0<K := div_pos (mul_pos (by linarith : 0<1+C) Dp) abpos
  let e := δ/K
  have ep : 0<e := div_pos dp Kp
  have t1 := single_L1 st g hc boundsP sameF
  have t2 := pair_L1 st g hc boundsP pairF
  change Tendsto (fun L => ∑ x, marginal P (L+w) x * |singleAverage sameF L x - ∑ a, p a * sameF a|) atTop (𝓝 0) at t1
  change Tendsto (fun L => ∑ x, ∑ y, marginal P (L+w) x * marginal P (L+w) y *
    |pairAverage pairF L x y - ∑ a, ∑ b, p a * p b * pairF a b|) atTop (𝓝 0) at t2
  rw [m1] at t1
  rw [m2] at t2
  obtain ⟨L,hL,hL'⟩ := ((t1.eventually_lt_const ep).and (t2.eventually_lt_const ep)).exists
  refine ⟨g+(L+w)+g,?_⟩
  rintro z ⟨j,hj,u,v,uv,eq⟩
  let v0 := mass P u*mass P v
  obtain ⟨T⟩ := bounds μ pres (hc.le.trans hC) cmpμ u v a b kg hj
  let q := marginal P (L+w)
  let s := singleAverage sameF L
  let f (z : Raw (L+w) × Raw (L+w)) := pairAverage pairF L z.1 z.2
  let Q (z : Raw (L+w) × Raw (L+w)) := T.A z.1*T.D z.2
  let prodq (z : Raw (L+w) × Raw (L+w)) := q z.1*q z.2
  have nnQ (z) : 0≤ Q z := mul_nonneg (T.nonnegA _) (T.nonnegD _)
  have bdQ (z) : Q z ≤ (D*v0)*prodq z := by
    have le := mul_le_mul (T.upperA z.1) (T.upperD z.2) (T.nonnegD _)
      (mul_nonneg (mul_nonneg (hc.le.trans hC) (P u).property.1) (marginal_nonneg ..))
    exact le.trans_eq (by dsimp only [D,v0,prodq,q,P];ring)
  have bdJ (x) : T.J x ≤ (D*v0)*q x := (T.upperJ x).trans_eq (by dsimp only [D,v0,q,P];ring)
  have totalQ : ∑ z,Q z=v0 := by
    simp only [Q,Fintype.sum_prod_type,←mul_sum,←sum_mul]
    exact congrArg₂ (· * ·) T.sumA T.sumD
  have pay := mul_nonneg Dp.le uv.le
  have Jerr := (weighted_error T.J q s (D*v0) j0 T.nonnegJ bdJ).trans
    (mul_le_mul_of_nonneg_left hL.le pay)
  rw [T.sumJ] at Jerr
  have band : ∑ z, prodq z*|f z-a0| ≤ e := by
    simpa only [Fintype.sum_prod_type,prodq,q,f,a0] using hL'.le
  have Perr := (weighted_error Q prodq f (D*v0) a0 nnQ bdQ).trans
    (mul_le_mul_of_nonneg_left band pay)
  rw [totalQ] at Perr
  let A (t : Fin L) (x : Raw (L+w)) := F (window t x)
  let B (t : Fin L) (x : Raw (L+w)) := H (window t x)
  have left (t : Fin L) (x : Raw (L+w)) : A t x = hit a t.val x := by
    simpa only [A,F,Nat.add_zero] using translated t x 0 a (by dsimp [w];omega)
  have right (t : Fin L) (x : Raw (L+w)) : B t x = hit b (t.val+a.length+k) x := by
    simpa only [B,H,Nat.add_assoc] using translated t x (a.length+k) b (by dsimp [w];omega)
  have hcmp := average_compare L T.J T.A T.D A B c C (fun t => by
    simpa only [left,right,hit_one T.A,hit_one T.D,hit_two T.J] using T.compare t)
  change c * (∑ z, Q z*f z) ≤ ∑ x, T.J x*s x ∧
    (∑ x, T.J x*s x) ≤ C*(∑ z,Q z*f z) at hcmp
  have result := cancel_errors hc.le hC uv abpos Dp.le ep.le Jerr Perr hcmp
  have ed : K*e=δ := by dsimp only [e]; field_simp [Kp.ne']
  change c-K*e ≤ ratio P j u v * ratio P k a b ∧ ratio P j u v * ratio P k a b ≤ C+K*e at result
  rw [ed] at result
  exact eq ▸ result

/-- On a stationary two-sided binary process a single finite positive lower
and finite upper comparison entails ψ-mixing of the complete past and future. -/
theorem one_gap (μ : ProbabilityMeasure Path) (pres : MeasurePreserving shift μ μ)
    (g : ℕ) {c C : ℝ} (hc : 0<c) (hC : c≤C) (h : Exterior.EventBounds μ g c C) :
    Exterior.PsiMixing μ := by
  let P := PathResults.law μ
  have mat := PathResults.all_marginals μ pres
  have hp := PathResults.stationary μ pres
  have cmp := (Exterior.product_iff μ P mat g c C).mpr h
  have ⟨low,ordered,sharpBounds⟩ := sharp hp hc cmp
  apply (Exterior.psi_iff μ P mat).mp
  apply mixing_of_stability hp hc cmp
  rintro r ⟨k,kg,a,b,pos,rfl⟩ δ hδ
  exact stable μ pres low ordered sharpBounds a b k kg pos δ hδ

theorem coefficient_limit (μ : ProbabilityMeasure Path) (pres : MeasurePreserving shift μ μ)
    (g : ℕ) {c C : ℝ} (hc : 0<c) (hC : c≤C) (h : Exterior.EventBounds μ g c C) :
    Tendsto (Exterior.coefficient μ) atTop (𝓝 0) :=
  (Exterior.coefficient_tends_zero_iff μ).mpr (one_gap μ pres g hc hC h)

end
end BDC.BradleyBinary
