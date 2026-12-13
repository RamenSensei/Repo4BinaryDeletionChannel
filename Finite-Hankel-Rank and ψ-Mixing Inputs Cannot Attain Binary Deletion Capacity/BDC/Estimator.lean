import BDC.CoreCondition

/-! TIT (4) in its real-threshold form. Constants and tuning parameters occur
before the window length and the supported opposite-side core. -/
namespace BDC.Estimator
open BDC.Channel BDC.Information BDC.Localization BDC.MaskWindow BDC.ActualSeam
open BDC.Source BDC.CountTail BDC.SeamBound BDC.Cuts BDC.CoreCondition
open BDC.Cylinders (Stationary Family)

noncomputable def estimate (d : ℝ) (hd1 : d≤1) (P : Family) (A t : Nat) (x y : Word) : Nat :=
  finish (plan d (1-d) 1 (sub_nonneg.mpr hd1) (BDC.Thinning.retained d P) t A x y)
    t (8*A) (initialRadius (1-d) t) (initialCenter (1-d) t)

noncomputable def error (d : ℝ) (hd1 : d≤1) (P : Family) (A t : Nat) (s : Sites) : Nat :=
  errorSize (estimate d hd1 P A t (raw s) (trace s)) (cnt s t)

private theorem subset {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ x, 0≤w x) (F G : Ω → Prop)
    (h : ∀ x, F x → G x) : mass w F ≤ mass w G := by
  classical
  unfold mass
  apply Finset.sum_le_sum
  intro x _
  by_cases f : F x
  · simp [f,h x f]
  · by_cases g : G x <;> simp [f,g,hw x]

theorem convert_tail (j : Nat) (D ρ : ℝ) (hd : 0≤D) (hρ : 0<ρ) (hr : ρ<1) :
    ∃ B b : ℝ, 0<B ∧ 0<b ∧ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ x, 0≤w x)
      (h1 : ∑ x, w x=1) (e : Ω → Nat),
      (∀ m : Nat, mass w (fun x => j+7*m<e x) ≤ D*ρ^m) →
        ∀ u : ℝ, 0≤u → mass w (fun x => u<(e x:ℝ)) ≤ B*Real.exp (-b*u) := by
  let b := -Real.log ρ/7
  have lg : Real.log ρ<0 := Real.log_neg hρ hr
  have bp : 0<b := by dsimp [b]; linarith
  let B := (D+1)*Real.exp (b*(j+7))
  refine ⟨B,b,by dsimp [B];positivity,bp,fun w hw h1 e tail u hu => ?_⟩
  have eq : B*Real.exp (-b*u) = (D+1)*Real.exp (b*((j:ℝ)+7-u)) := by
    dsimp [B]; rw [mul_assoc,← Real.exp_add];congr 2;ring
  rw [eq]
  by_cases h : (j:ℝ)≤u
  · let m := ⌊(u-j)/7⌋₊
    have low := Nat.floor_le (show 0≤(u-j)/7 by linarith)
    have up := Nat.lt_floor_add_one ((u-j)/7)
    have ul : (j:ℝ)+7*(m:ℝ)≤u := by dsimp [m]; linarith
    have inc := subset w hw (fun x => u < (e x:ℝ)) (fun x => j+7*m<e x) (fun x hx => by
      exact_mod_cast lt_of_le_of_lt ul hx)
    have hp : ρ^m ≤ Real.exp (b*((j:ℝ)+7-u)) := by
      rw [← Real.exp_log hρ,← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      dsimp [m,b]
      nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr up) lg]
    exact (inc.trans (tail m)).trans (mul_le_mul (by linarith) hp (pow_nonneg hρ.le _) (by linarith))
  · have one := subset w hw (fun x => u < (e x:ℝ)) (fun _ => True) (fun _ _ => trivial)
    have exp1 : 1≤Real.exp (b*((j:ℝ)+7-u)) := Real.one_le_exp_iff.mpr (mul_nonneg bp.le (by linarith))
    simp [mass,h1] at one
    exact one.trans ((show (1:ℝ)≤D+1 by linarith).trans (le_mul_of_one_le_right (by linarith) exp1))

/-- The scan is a function only of (X,Y) even conditionally on the old core.
All raw sites and Bernoulli decisions in the probabilities belong to one ordinary
unmarked deletion experiment. -/
theorem one_sided {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family) (hP : Stationary P)
    (g₀ : Nat) {c C : ℝ} (hc : 0<c) (hc1 : c≤1) (hC : 1≤C) (bounds : ProductBounds P g₀ c C)
    (letters : ∀ b : Bool, 0 < BDC.Cylinders.mass P [b]) (hRate : 0 < BDC.Rate.rate d P) :
    ∃ (A : Nat) (B b : ℝ), 0<A ∧ 0<B ∧ 0<b ∧
      (∀ n t : Nat, t≤n → ∀ u : ℝ, 0≤u →
        mass (maskLaw (marginal P n) d (1-d))
          (fun z => u < (error d hd1.le P A t (sites z.1 z.2):ℝ)) ≤ B*Real.exp (-b*u)) ∧
      (∀ (t g k tail : Nat), g₀≤g → ∀ v : Raw k, 0<marginal P k v → ∀ u : ℝ, 0≤u →
        let n := t+g+k+tail
        let w := maskLaw (marginal P n) d (1-d)
        let W := fun z => core (t+g) k v (sites z.1 z.2)
        mass (givenCore w W) (fun z => u < (error d hd1.le P A t (sites z.1 z.2):ℝ)) ≤ B*Real.exp (-b*u)) := by
  obtain ⟨A,B,ρ,hA,hB,hρ,hu,stage⟩ := stage_bounds hd hd1 P hP g₀ hc hc1 hC bounds letters hRate
  let D := C*2+(C*B)/(1-ρ)
  have DC : 0≤D := by dsimp [D]; have := sub_pos.mpr hu; have := zero_lt_one.trans_le hC; positivity
  obtain ⟨K,b,hK,hb,conv⟩ := convert_tail (8*A) D ρ DC hρ hu
  refine ⟨A,K,b,hA,hK,hb,?_,?_⟩
  · intro n t ht u hu'
    let w := maskLaw (marginal P n) d (1-d)
    let s (z : Raw n × Raw n) := sites z.1 z.2
    have co := stage n t ht
    apply conv w (law_nonneg hd.le (by linarith) P n) (law_total (by ring) P hP n) _ _ u hu'
    intro m
    have bd := exponential_error w (law_nonneg hd.le (by linarith) P n)
      (fun z => actualPlan d hd1.le P t A (s z)) (fun z => truth (1-d) t A (s z))
      t (8*A) (initialRadius (1-d) t) (initialCenter (1-d) t) (center_in_range (by linarith) (by linarith) t)
      (fun z => geometry d (1-d) 1 (by linarith) (by linarith) (BDC.Thinning.retained d P) t A (8*A) (s z))
      (A:=2) (B:=B) (ρ:=ρ) (by norm_num) hB.le hρ.le hu co.1 co.2 m
    refine bd.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ.le _))
    dsimp [D]
    have bb : B≤C*B := le_mul_of_one_le_left hB.le hC
    exact add_le_add (by linarith) (div_le_div_of_nonneg_right bb (by linarith))
  · intro t g k tail hg v hv u hu'
    let n := t+g+k+tail
    let w := maskLaw (marginal P n) d (1-d)
    let W := fun z : Raw n × Raw n => core (t+g) k v (sites z.1 z.2)
    let s (z : Raw n × Raw n) := sites z.1 z.2
    have hW : mass w W = marginal P k v := core_mass (by ring) P hP t g k tail v
    have hn : ∀ x, 0 ≤ givenCore w W x := fun x => by
      unfold givenCore; split <;> first | exact div_nonneg (law_nonneg hd.le (by linarith) P n x) (hW.symm ▸ hv.le) | rfl
    have ht : ∑ x, givenCore w W x=1 := by
      have H := givenCore_mass w W (fun _ => True)
      simp only [and_true,div_self (hW.symm ▸ hv.ne')] at H; simpa [mass] using H
    have cond := conditional_side hd.le (sub_nonneg.mpr hd1.le) (by ring) P hP bounds t g k tail hg v hv
    obtain ⟨co,pr⟩ := stage t t le_rfl
    have cp := zero_lt_one.trans_le hC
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
      exact h.trans ((mul_le_mul_of_nonneg_left co cp.le).trans_eq (by ring))
    · intro j hj hj'
      let ev (s : Sites) := Bad (actualPlan d hd1.le P t A s) (truth (1-d) t A s) j
      have red (x : Raw n × Raw n) : ev ((sites x.1 x.2).take t) ↔ ev (sites x.1 x.2) :=
        (BDC.CoreCondition.eq_on_take hd.le hd1 P t A j hj' (by omega) _ (by rw [sites_len]; dsimp [n]; omega)).symm
      have h := cond ev; simp only [red] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (pr j hj hj') cp.le).trans_eq (by ring))

end BDC.Estimator
