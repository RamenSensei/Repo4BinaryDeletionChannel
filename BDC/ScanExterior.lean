import BDC.ExteriorStage
import BDC.MaskLinear
import BDC.LeftProbe
import Mathlib.Analysis.SpecificLimits.Normed

namespace BDC.ScanExterior
open BDC.Channel BDC.Information BDC.Localization BDC.MaskWindow BDC.Probe BDC.Cuts
open BDC.Source BDC.Rate BDC.ActualSeam BDC.ExteriorStage
open BDC.Cylinders (Stationary Family)
open BDC.Thinning (retained)

private theorem before (x v : Word) (o k : Nat) (h : o+k ≤ x.length) :
    fragment (x++v) (x.length-o) k = ((x.reverse.drop o).take k).reverse := by
  unfold fragment
  rw [List.take_drop,List.take_append_of_le_length (by omega),List.drop_reverse,List.take_reverse,
    List.reverse_reverse,List.length_take]
  congr 1 <;> (congr 1 <;> omega)

private theorem after (x v tail : Word) (o k : Nat) (h : o+k ≤ v.length) :
    fragment (x++(v++tail)) (x.length+o+k) k = (v.drop o).take k := by
  unfold fragment
  rw [Nat.add_sub_cancel,List.drop_length_add_append,List.take_drop,List.take_append_of_le_length h,
    ← List.take_drop]

noncomputable def L (d : ℝ) (Q : Word → ℝ) (a w o k m : Nat) (s : Sites) : ℝ :=
  let v := s.take (a+w)
  leftFalseAt d Q (raw (v.drop a)) (trace (v.take a)) o k m 1

noncomputable def R (d : ℝ) (Q : Word → ℝ) (a w g o k m : Nat) (s : Sites) : ℝ :=
  let v := (s.drop a).take (w+g)
  falseAt d Q (raw (v.take w)) (trace (v.drop w)) o k m 1

noncomputable def ext (d : ℝ) (hr : 0 ≤ 1-d) (Q : Word → ℝ) (t A J : Nat) (s : Sites) : Prop :=
  let z := truth (1-d) t A s
  let p := plan d (1-d) 1 hr Q t A (raw s) (trace s)
  exteriorHit p.trace (p.test J) (z.left J) (z.right J) z.cut J (p.maxLen J)

theorem witnesses {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1) (Q : Word → ℝ) (t A J : Nat)
    (hj : 0<J) (hJ : J ≤ initialRadius (1-d) t) (s : Sites) (he : ext d (sub_nonneg.mpr hd1.le) Q t A J s) :
    let a := startRaw (1-d) t A J
    let w := width A J
    let g := gapSites (1-d) J
    ∃ o ≤ 4*J, ∃ k ≤ w, L d Q a w o k (blocks A J) s=1 ∨ R d Q a w g o k (blocks A J) s=1 := by
  classical
  let r := 1-d
  let a := startRaw r t A J
  let w := width A J
  let g := gapSites r J
  have fit := probe_fits (r:=r) (by dsimp [r]; linarith) (by dsimp [r]; linarith) t A J hJ hj
  have aw : a+w=endRaw r t J := by dsimp [a,w,g,startRaw,endRaw] at *; omega
  have awg : (a+w)+g=t := by dsimp [a,w,g,startRaw,endRaw] at *; omega
  let l := s.take a
  let p := (s.drop a).take w
  let z := (s.drop (a+w)).take g
  let e := s.drop ((a+w)+g)
  have cut0 : cnt s a=(trace l).length := rfl
  have cut1 : cnt s (endRaw r t J) = (trace l).length+(trace p).length :=
    aw ▸ count_append s a w
  have cut2 : cnt s t = (trace l).length+(trace p).length+(trace z).length := by
    have eq := count_append s (a+w) g
    rw [awg] at eq
    have eq1 := cut1
    rw [← aw] at eq1
    rw [eq,eq1]
  have split : trace s = (trace l++trace p)++(trace z++trace e) := by
    simp only [← trace_append,l,p,z,e,← List.take_add,← List.append_assoc,List.take_append_drop]
  have rawEq : ((raw s).drop a).take w = raw p := by simp [raw,p]
  have takeL : (s.take (a+w)).take a = l := by simp [l,List.take_take]
  have dropL : (s.take (a+w)).drop a = p := by simp [p,List.drop_take]
  have takeR : ((s.drop a).take (w+g)).take w = p := by simp [p,List.take_take]
  have dropR : ((s.drop a).take (w+g)).drop w = z := by simp [z,List.drop_take,List.drop_drop]
  change exteriorHit (trace s) (fun y => @decide (Passes d r 1 Q (blocks A J) (((raw s).drop a).take w) y)
    (Classical.propDecidable _)) (cnt s a) (cnt s (endRaw r t J)) (cnt s t) J w at he
  rw [cut0,cut1,cut2,split,rawEq] at he
  obtain ⟨o,k,ho,_,hk,h⟩ := he
  refine ⟨o,ho,k,hk,?_⟩
  rcases h with ⟨bound,pass⟩ | ⟨bound,pass⟩
  · rw [decide_eq_true_eq,List.append_assoc,before _ _ _ _ bound] at pass
    left; change L d Q a w o k (blocks A J) s=1
    simp [L,dropL,takeL,leftFalseAt,bound,pass,r]
  · have hh : o+k ≤ (trace z).length := by omega
    rw [decide_eq_true_eq,← List.length_append,after _ _ _ _ _ hh] at pass
    right; change R d Q a w g o k (blocks A J) s=1
    simp [R,takeR,dropR,falseAt,hh,pass,r]


private theorem prob (p : Prop) : 0 ≤ @ite ℝ p (Classical.propDecidable _) 1 0 := by split <;> norm_num

/-- Two polynomially many finite candidates can be absorbed in a larger
geometric rate, uniformly down to the first positive integer radius. -/
theorem polynomial_geometric (q : ℝ) (hq : 0<q) (hq1 : q<1) :
    ∃ B ρ : ℝ, 0<B ∧ 0<ρ ∧ ρ<1 ∧ ∀ J : Nat, (J:ℝ)^2*q^J ≤ B*ρ^J := by
  let ρ := (1+q)/2
  have hp : 0<ρ := by dsimp [ρ]; linarith
  have hu : ρ<1 := by dsimp [ρ]; linarith
  have hdiv : q/ρ<1 := (div_lt_one hp).mpr (by dsimp [ρ]; linarith)
  obtain ⟨B,hB⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (div_nonneg hq.le hp.le) hdiv).bddAbove_range
  refine ⟨max B 1,ρ,lt_of_lt_of_le zero_lt_one (le_max_right ..),hp,hu,fun J => ?_⟩
  have bd := hB ⟨J,rfl⟩
  change (J:ℝ)^2*(q/ρ)^J ≤ B at bd
  have h := mul_le_mul_of_nonneg_right (bd.trans (le_max_left B 1)) (pow_nonneg hp.le J)
  rwa [div_pow,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')] at h

/-- Finite left and right tests measured under the original raw law. -/
def FalseTests (d : ℝ) (P : Family) : Prop :=
  (∃ B : ℝ, 0 < B ∧ ∀ u n o k m α,
    (∑ x : Raw n, BDC.Cylinders.mass P (List.ofFn x++u) *
      expect d (1-d) (List.ofFn x) (fun z => leftFalseAt d (retained d P) u z o k m α)) ≤
      B*BDC.Cylinders.mass P u*Real.exp (-(m:ℝ)*α)) ∧
  (∃ B : ℝ, 0 < B ∧ ∀ u n o k m α, falseMass d P (retained d P) u n o k m α ≤
    B*BDC.Cylinders.mass P u*Real.exp (-(m:ℝ)*α))

theorem exterior_of_tests {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family) (hP : Stationary P)
    (bounds : FalseTests d P) (A : Nat) (hA : 0<A) :
    ∃ B ρ : ℝ, 0<B ∧ 0<ρ ∧ ρ<1 ∧ ∀ (n t J : Nat), t≤n → 0<J → J ≤ initialRadius (1-d) t →
      mass (maskLaw (marginal P n) d (1-d))
        (fun z => ext d (sub_nonneg.mpr hd1.le) (retained d P) t A J (sites z.1 z.2)) ≤ B*ρ^J := by
  classical
  obtain ⟨⟨bL,hl,leftbd⟩,⟨bR,hr,rightbd⟩⟩ := bounds
  let q := Real.exp (-1)
  have qpos : 0<q := Real.exp_pos _
  obtain ⟨r,rpos,ru,bgeo⟩ := geometric_blocks A hA q qpos (Real.exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨M,ρ,hm,hρ,hρ1,poly⟩ := polynomial_geometric r rpos ru
  refine ⟨10*(bL+bR)*(1/q)*M,ρ,by positivity,hρ,hρ1,fun n t J ht hj hJ => ?_⟩
  let a := startRaw (1-d) t A J
  let w := width A J
  let g := gapSites (1-d) J
  let m := blocks A J
  let Q := retained d P
  let LL (o k : Nat) := L d Q a w o k m
  let RR (o k : Nat) := R d Q a w g o k m
  let T (s : Sites) := ∑ o ∈ Finset.range (4*J+1), ∑ k ∈ Finset.range (w+1), (LL o k s+RR o k s)
  have lpos (o k : Nat) (s : Sites) : 0≤LL o k s := prob _
  have rpos' (o k : Nat) (s : Sites) : 0≤RR o k s := prob _
  have cap (s : Sites) : (@ite ℝ (ext d (sub_nonneg.mpr hd1.le) Q t A J s) (Classical.propDecidable _) 1 0) ≤ T s := by
    have non (o k : Nat) := add_nonneg (lpos o k s) (rpos' o k s)
    split
    · rename_i h
      obtain ⟨o,ho,k,hk,e⟩ := witnesses hd.le hd1 Q t A J hj hJ s h
      have hh : 1 ≤ LL o k s+RR o k s := by
        rcases e with e|e
        · change LL o k s=1 at e; linarith [rpos' o k s]
        · change RR o k s=1 at e; linarith [lpos o k s]
      exact hh.trans ((Finset.single_le_sum (fun k _ => non o k) (Finset.mem_range.mpr (by omega : k<w+1))).trans
        (Finset.single_le_sum (fun o _ => Finset.sum_nonneg (fun k _ => non o k)) (Finset.mem_range.mpr (by omega : o<4*J+1))))
    · exact Finset.sum_nonneg fun o _ => Finset.sum_nonneg fun k _ => non o k
  have fit := probe_fits (r:=1-d) (by linarith) (by linarith) t A J hJ hj
  have geom : a+(w+g) ≤ n := by dsimp [a,w,g,startRaw,endRaw] at *; omega
  have sides (o k : Nat) : E d (1-d) P n (fun s => LL o k s+RR o k s) ≤ (bL+bR)*q^m := by
    have rbd := right_window d P hP Q n a w g o k m geom 1 bR (fun u => rightbd u g o k m 1)
    have aw : a+w ≤ n := by omega
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le aw
    have lb : E d (1-d) P n (LL o k) ≤ bL*Real.exp (-(m:ℝ)*1) := by
      rw [hs]
      change E d (1-d) P ((a+w)+s) (fun u => (fun v =>
        leftFalseAt d Q (raw (v.drop a)) (trace (v.take a)) o k m 1) (u.take (a+w))) ≤ _
      rw [E_take d (1-d) (by ring) P hP (a+w) s (fun v => leftFalseAt d Q (raw (v.drop a)) (trace (v.take a)) o k m 1),left_pair d P (fun u z => leftFalseAt d Q u z o k m 1) a w]
      refine (Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => leftbd (List.ofFn u) a o k m 1)).trans_eq ?_
      rw [← Finset.sum_mul,← Finset.mul_sum]
      have one := marginal_total P hP w; unfold marginal at one; rw [one,mul_one]
    rw [E_add]
    change E d (1-d) P n (RR o k) ≤ _ at rbd
    have ee : q^m=Real.exp (-(m:ℝ)*1) := by dsimp [q];rw [← Real.exp_nat_mul];ring_nf
    rw [ee]; linarith
  rw [event_mass d (1-d) P (ext d (sub_nonneg.mpr hd1.le) Q t A J)]
  refine (E_mono hd.le (sub_nonneg.mpr hd1.le) P n _ T cap).trans ?_
  unfold T
  rw [E_sum d (1-d) P n _ (fun o s => ∑ k ∈ Finset.range (w+1), (LL o k s+RR o k s))]
  simp_rw [E_sum d (1-d) P n _ (fun k s => LL _ k s+RR _ k s)]
  refine (Finset.sum_le_sum (fun o _ => Finset.sum_le_sum (fun k _ => sides o k))).trans ?_
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ,Nat.cast_mul,Nat.cast_ofNat]
  have hw : w ≤ J := by have := width_small A J; dsimp [w]; omega
  have hw' : (w:ℝ) ≤ J := by exact_mod_cast hw
  have jp : (1:ℝ) ≤ J := by exact_mod_cast hj
  have fac : (4*(J:ℝ)+1)*(w+1) ≤ 10*(J:ℝ)^2 :=
    calc _ ≤ (5*(J:ℝ))*(2*J) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
         _ = _ := by ring
  calc
    _ = ((4*(J:ℝ)+1)*(w+1))*((bL+bR)*q^m) := by ring
    _ ≤ (10*(J:ℝ)^2)*((bL+bR)*((1/q)*r^J)) :=
      mul_le_mul fac (mul_le_mul_of_nonneg_left (bgeo J) (by linarith)) (by positivity) (by positivity)
    _ = (10*(bL+bR)*(1/q))*((J:ℝ)^2*r^J) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (poly J) (by positivity : 0 ≤ 10*(bL+bR)*(1/q))).trans_eq (by ring)

theorem exterior_stage {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family) (hP : Stationary P)
    (g₀ : Nat) {c C : ℝ} (hc : 0<c) (hC : 0<C) (bounds : ProductBounds P g₀ c C)
    (letters : ∀ b : Bool, 0 < BDC.Cylinders.mass P [b]) (A : Nat) (hA : 0<A) :
    ∃ B ρ : ℝ, 0<B ∧ 0<ρ ∧ ρ<1 ∧ ∀ (n t J : Nat), t≤n → 0<J → J ≤ initialRadius (1-d) t →
      mass (maskLaw (marginal P n) d (1-d))
        (fun z => ext d (sub_nonneg.mpr hd1.le) (retained d P) t A J (sites z.1 z.2)) ≤ B*ρ^J := by
  apply exterior_of_tests hd hd1 P hP _ A hA
  exact ⟨fixed_left_false hd hd1 P hP g₀ hc hC bounds letters,
    fixed_false_test hd hd1 P hP g₀ hc hC bounds letters⟩

end BDC.ScanExterior
