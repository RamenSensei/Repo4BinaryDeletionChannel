import BDC.PhaseFull
import BDC.CyclicGenuine

/-! The real-threshold localization estimate in a cyclic law. -/
namespace BDC.PhaseEstimator
open BDC.Channel BDC.Information BDC.Localization BDC.MaskWindow BDC.ActualSeam
open BDC.Source BDC.CountTail BDC.SeamBound BDC.Cuts BDC.CoreCondition BDC.Estimator
open BDC.CyclicGeometry BDC.PhaseFull
open BDC.Cylinders (Stationary Family)

private theorem compare {d r : ℝ} (hd : 0≤d) (hr : 0≤r) {P : Family} (S : System P)
    (i : Fin S.h) (n : Nat) (F : Raw n × Raw n → Prop) :
    mass (maskLaw (marginal (S.phases i) n) d r) F ≤ S.h*mass (maskLaw (marginal P n) d r) F := by
  classical
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum;intro z _
  by_cases h : F z
  · simp only [h,if_true,maskLaw]
    exact (mul_le_mul_of_nonneg_right (PhaseCore.atom_le S i (List.ofFn z.1)) (weight_nonneg hd hr _)).trans_eq (by unfold marginal; ring)
  · simp [h]

/-- Joint uniformity over every phase, all finite windows, every real error
threshold, and every positive-probability same-realization core at any position
beyond the fixed guard. No alignment of the core or cut is imposed. -/
theorem one_sided {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P)
    (hP : Stationary P) (letters : ∀ b : Bool, 0<BDC.Cylinders.mass P [b])
    (positive : 0<BDC.Rate.rate d P) :
    ∃ (A : Nat) (B b : ℝ), 0<A ∧ 0<B ∧ 0<b ∧
      (∀ (i : Fin S.h) (n t : Nat), t≤n → ∀ u : ℝ, 0≤u →
        mass (maskLaw (marginal (S.phases i) n) d (1-d))
          (fun z => u < (error d hd1.le P A t (sites z.1 z.2):ℝ)) ≤ B*Real.exp (-b*u)) ∧
      (∀ (i : Fin S.h) (t g k tail : Nat), S.h+S.G≤g → ∀ v : Raw k,
        0<marginal (S.phases (S.advance i (t+g))) k v → ∀ u : ℝ, 0≤u →
        let n := t+g+k+tail
        let w := maskLaw (marginal (S.phases i) n) d (1-d)
        let W := fun z => core (t+g) k v (sites z.1 z.2)
        mass (givenCore w W) (fun z => u < (error d hd1.le P A t (sites z.1 z.2):ℝ)) ≤ B*Real.exp (-b*u)) := by
  obtain ⟨A,B,ρ,hA,hB,hρ,hu,stage⟩ := S.stages hd hd1 hP letters (S.genuine hd hd1 hP letters positive)
  let C := (max 1 S.C)*S.h
  have hp : (0:ℝ)<S.h := by exact_mod_cast S.positive
  have ch : 0<C := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left ..)) hp
  have hC : (S.h:ℝ)≤C := le_mul_of_one_le_left hp.le (le_max_left ..)
  have oldC : S.C*S.h ≤ C := mul_le_mul_of_nonneg_right (le_max_right ..) hp.le
  let D := C*2+(C*B)/(1-ρ)
  have DC : 0≤D := by dsimp [D]; have := sub_pos.mpr hu; positivity
  obtain ⟨K,b,hK,hb,conv⟩ := convert_tail (8*A) D ρ DC hρ hu
  refine ⟨A,K,b,hA,hK,hb,?_,?_⟩
  have lift {f : ℝ} (h : 0≤f) (u v : ℝ) (hu' : u≤S.C*S.h*v) (hv : v≤f) (hv0 : 0≤v) :
      u≤C*f := hu'.trans (mul_le_mul oldC hv hv0 ch.le)
  · intro i n t ht u hu'
    let w := maskLaw (marginal (S.phases i) n) d (1-d)
    let s (z : Raw n × Raw n) := sites z.1 z.2
    have co := stage n t ht
    have wt : ∑ x, w x=1 := by
      rw [Fintype.sum_prod_type]; simp [w,maskLaw,← Finset.mul_sum,mask_total _ (show d+(1-d)=1 by ring),CyclicMean.phase_total S i]
    apply conv w (law_nonneg hd.le (by linarith) (S.phases i) n) wt _ _ u hu'
    intro m
    apply exponential_error w (law_nonneg hd.le (by linarith) (S.phases i) n)
      (fun z => actualPlan d hd1.le P t A (s z)) (fun z => truth (1-d) t A (s z))
      t (8*A) (initialRadius (1-d) t) (initialCenter (1-d) t) (center_in_range (by linarith) (by linarith) t)
      (fun z => geometry d (1-d) 1 (by linarith) (by linarith) (BDC.Thinning.retained d P) t A (8*A) (s z))
      (A:=C*2) (B:=C*B) (ρ:=ρ) (by positivity) (by positivity) hρ.le hu _ _ m
    · have h := (compare hd.le (sub_nonneg.mpr hd1.le) S i n _).trans (mul_le_mul_of_nonneg_left co.1 hp.le)
      exact h.trans ((mul_le_mul_of_nonneg_right hC (show 0≤2*ρ^t by positivity)).trans_eq (by ring))
    · intro j hj hj'
      have h := (compare hd.le (sub_nonneg.mpr hd1.le) S i n _).trans (mul_le_mul_of_nonneg_left (co.2 j hj hj') hp.le)
      exact h.trans ((mul_le_mul_of_nonneg_right hC (show 0≤B*ρ^j by positivity)).trans_eq (by ring))
  · intro i t g k tail hg v hv u hu'
    let n := t+g+k+tail
    let w := maskLaw (marginal (S.phases i) n) d (1-d)
    let W := fun z : Raw n × Raw n => core (t+g) k v (sites z.1 z.2)
    let s (z : Raw n × Raw n) := sites z.1 z.2
    have hW : mass w W = marginal (S.phases (S.advance i (t+g))) k v := core_probability (by ring) S i t g k tail v
    have hn : ∀ x, 0 ≤ givenCore w W x := fun x => by
      unfold givenCore; split <;> first | exact div_nonneg (law_nonneg hd.le (by linarith) (S.phases i) n x) (hW.symm ▸ hv.le) | rfl
    have ht : ∑ x, givenCore w W x=1 := by
      have H := givenCore_mass w W (fun _ => True)
      simp only [and_true,div_self (hW.symm ▸ hv.ne')] at H; simpa [mass] using H
    have cond := side hd.le (sub_nonneg.mpr hd1.le) (by ring) S i t g k tail hg v hv
    obtain ⟨co,pr⟩ := stage t t le_rfl
    apply conv (givenCore w W) hn ht _ _ u hu'
    intro m
    apply exponential_error (givenCore w W) hn
      (fun z => actualPlan d hd1.le P t A (s z)) (fun z => truth (1-d) t A (s z))
      t (8*A) (initialRadius (1-d) t) (initialCenter (1-d) t) (center_in_range (by linarith) (by linarith) t)
      (fun z => geometry d (1-d) 1 (by linarith) (by linarith) (BDC.Thinning.retained d P) t A (8*A) (s z))
      (A:=C*2) (B:=C*B) (ρ:=ρ) (by positivity) (by positivity) hρ.le hu _ _ m
    · let ev (s : Sites) := ¬Close (initialCenter (1-d) t) (cnt s t) (initialRadius (1-d) t)
      have reduced (s : Sites) : ev (s.take t) ↔ ev s := by simp [ev,cnt,List.take_take]
      have h := cond ev
      simp only [fun (x : Raw n × Raw n) => reduced (sites x.1 x.2)] at h
      exact h.trans ((mul_le_mul_of_nonneg_left co (mul_nonneg S.upper_pos.le hp.le)).trans
        ((mul_le_mul_of_nonneg_right oldC (show 0≤2*ρ^t by positivity)).trans_eq (by ring)))
    · intro j hj hj'
      let ev (s : Sites) := Bad (actualPlan d hd1.le P t A s) (truth (1-d) t A s) j
      have red (x : Raw n × Raw n) : ev ((sites x.1 x.2).take t) ↔ ev (sites x.1 x.2) :=
        (BDC.CoreCondition.eq_on_take hd.le hd1 P t A j hj' (by omega) _ (by rw [sites_len]; dsimp [n]; omega)).symm
      have h := cond ev; simp only [red] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (pr j hj hj') (mul_nonneg S.upper_pos.le hp.le)).trans
        ((mul_le_mul_of_nonneg_right oldC (show 0≤B*ρ^j by positivity)).trans_eq (by ring)))

end BDC.PhaseEstimator
