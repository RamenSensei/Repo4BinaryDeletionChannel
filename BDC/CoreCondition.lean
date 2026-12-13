import BDC.CoreWindow
import BDC.SeamBound

/-! TIT V.4, conditioning on a separated old raw core in the actual finite sample space. -/
namespace BDC.CoreCondition
open BDC.Channel BDC.Information BDC.Localization BDC.MaskWindow BDC.ActualSeam
open BDC.Source BDC.SeamBound BDC.CoreWindow BDC.Cuts BDC.SeamLaw
open BDC.Cylinders (Stationary Family)

noncomputable def core (p k : Nat) (v : Raw k) (s : Sites) : Prop :=
  raw ((s.drop p).take k)=List.ofFn v

noncomputable def ind (p : Prop) : ℝ := @ite ℝ p (Classical.propDecidable _) 1 0

/-- The probability of the condition is exactly its stationary cylinder mass,
including when the outward side and the unused last segment are nonempty. -/
theorem core_mass {d r : ℝ} (hdr : d+r=1) (P : Family) (hP : Stationary P) (t g k tail : Nat) (v : Raw k) :
    mass (maskLaw (marginal P (t+g+k+tail)) d r) (fun z => core (t+g) k v (sites z.1 z.2)) =
      marginal P k v := by
  classical
  rw [event_mass d r P (core (t+g) k v)]
  change E d r P _ (fun s => ind (raw ((s.drop (t+g)).take k)=List.ofFn v)) = _
  rw [subwindow d r hdr P hP _ (t+g) k (by omega) (fun s => ind (raw s=List.ofFn v))]
  simp only [E,maskAvg,raw_sites,List.ofFn_inj,← Finset.sum_mul,mask_total _ hdr,one_mul]
  simp [ind,mul_ite]

/-- Every event on the entire outward finite masked side inherits the one-gap
domination constant under conditioning on the opposite core, uniformly in its mass. -/
theorem conditional_side {d r : ℝ} (hd : 0≤d) (hr : 0≤r) (hdr : d+r=1) (P : Family)
    (hP : Stationary P) {g₀ : Nat} {c C : ℝ} (bounds : ProductBounds P g₀ c C)
    (t g k tail : Nat) (hg : g₀≤g) (v : Raw k) (hv : 0<marginal P k v) (F : Sites → Prop) :
    let w := maskLaw (marginal P (t+g+k+tail)) d r
    let W := fun z => core (t+g) k v (sites z.1 z.2)
    mass (givenCore w W) (fun z => F ((sites z.1 z.2).take t)) ≤
      C * mass (maskLaw (marginal P t) d r) (fun z => F (sites z.1 z.2)) := by
  classical
  dsimp only
  rw [givenCore_mass,core_mass hdr P hP,div_le_iff₀ hv,
    event_mass d r P (fun s => core (t+g) k v s ∧ F (s.take t)),event_mass d r P F]
  have bd := core_upper hd hr hdr P hP bounds t g k tail hg v (fun s => ind (F s))
    (fun s => by dsimp [ind];split <;> norm_num)
  have eq (s : Sites) : ind (core (t+g) k v s ∧ F (s.take t)) =
      (if raw ((s.drop (t+g)).take k)=List.ofFn v then ind (F (s.take t)) else 0) := by
    by_cases h : core (t+g) k v s <;> simp [ind,core] at h ⊢ <;> simp [h]
  change E d r P _ (fun s => ind (core (t+g) k v s ∧ F (s.take t))) ≤ C * E d r P _ (fun s => ind (F s)) * marginal P k v
  simp_rw [eq]
  exact bd.trans_eq (by unfold marginal; ring)

theorem eq_on_take {d : ℝ} (hd : 0≤d) (hd1 : d<1) (P : Family) (t A J : Nat)
    (hj : J ≤ initialRadius (1-d) t) (hpos : 0<J) (s : Sites) (ht : t≤s.length) :
    Bad (actualPlan d hd1.le P t A s) (truth (1-d) t A s) J ↔
      Bad (actualPlan d hd1.le P t A (s.take t)) (truth (1-d) t A (s.take t)) J := by
  have hh := BDC.MaskedSide.bad_on_side d (1-d) 1 (by linarith) (by linarith) (BDC.Thinning.retained d P)
    A J (s.take t) (s.drop t)
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left ht] at hh
  exact hh hj hpos

/-- The old-cut conditional entropy on the unmarked observation, under a fixed
supported word of arbitrary length and an intervening one-gap buffer. The same
D applies to every word and placement, including the cut t=0. -/
theorem conditioned_old_cut {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family) (hP : Stationary P)
    (g₀ : Nat) {c C : ℝ} (hc : 0<c) (hc1 : c≤1) (hC : 1≤C) (bounds : ProductBounds P g₀ c C)
    (letters : ∀ b : Bool, 0 < BDC.Cylinders.mass P [b]) (hRate : 0 < BDC.Rate.rate d P) :
    ∃ D : ℝ, 0≤D ∧ ∀ (t g k tail : Nat), g₀≤g → ∀ v : Raw k, 0<marginal P k v →
      let n := t+g+k+tail
      let w := maskLaw (marginal P n) d (1-d)
      let W := fun z => core (t+g) k v (sites z.1 z.2)
      conditionalCutEntropy (cutJoint (givenCore w W) (observe n) (fun z => cnt (sites z.1 z.2) t)) (t+1) ≤ D := by
  obtain ⟨A,B,ρ,_,hb,hρ,hu,stage⟩ := stage_bounds hd hd1 P hP g₀ hc hc1 hC bounds letters hRate
  let D := Real.log 3 / Real.log 2 + ((8*A:Nat) + 7*(C*2+C*B/(1-ρ))/(1-ρ))
  have Cpos : 0<C := zero_lt_one.trans_le hC
  have pos : 0≤D := by
    dsimp [D]
    have h1 : 0<1-ρ := by linarith
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    have := Real.log_pos (by norm_num : (1:ℝ)<3)
    positivity
  refine ⟨D,pos,fun t g k tail hg v hv => ?_⟩
  let n := t+g+k+tail
  let w := maskLaw (marginal P n) d (1-d)
  let W := fun z : Raw n × Raw n => core (t+g) k v (sites z.1 z.2)
  have hW : mass w W = marginal P k v := core_mass (by ring) P hP t g k tail v
  have hn : ∀ x, 0 ≤ givenCore w W x := fun x => by
    unfold givenCore; split <;> first | exact div_nonneg (law_nonneg hd.le (by linarith) P n x) (hW.symm ▸ hv.le) | rfl
  have ht : ∑ x, givenCore w W x=1 := by
    have H := givenCore_mass w W (fun _ => True)
    simp only [and_true,div_self (hW.symm ▸ hv.ne')] at H; simpa [mass] using H
  let z (x : Raw n × Raw n) := truth (1-d) t A (sites x.1 x.2)
  let f (z : Raw n × BDC.Subadditivity.Out n) :=
    plan d (1-d) 1 (sub_nonneg.mpr hd1.le) (BDC.Thinning.retained d P) t A (List.ofFn z.1)
      (BDC.Subadditivity.word n z.2)
  have eq (x : Raw n × Raw n) : f (observe n x) = actualPlan d hd1.le P t A (sites x.1 x.2) := by
    simp only [f,observe_word,actualPlan,raw_sites]; rfl
  have cond := conditional_side hd.le (sub_nonneg.mpr hd1.le) (by ring) P hP bounds t g k tail hg v hv
  obtain ⟨co,pr⟩ := stage t t le_rfl
  apply old_cut_entropy_bound (givenCore w W) hn ht (observe n) f z t (8*A) (initialRadius (1-d) t) (initialCenter (1-d) t)
    (BDC.CountTail.center_in_range (by linarith) (by linarith) t) _ (A:=C*2) (B:=C*B) (ρ:=ρ) (by positivity) (by positivity) hρ.le hu 
  · let event (s : Sites) := ¬Close (initialCenter (1-d) t) (cnt s t) (initialRadius (1-d) t)
    have eq' (s : Sites) : event (s.take t) ↔ event s := by simp [event,cnt,List.take_take]
    have co' := cond event
    simp only [fun (x : Raw n × Raw n) => eq' (sites x.1 x.2)] at co'
    exact co'.trans ((mul_le_mul_of_nonneg_left co Cpos.le).trans_eq (by ring))
  · intro j hj hj'
    let event (s : Sites) := Bad (actualPlan d hd1.le P t A s) (truth (1-d) t A s) j
    have eq' (x : Raw n × Raw n) : event ((sites x.1 x.2).take t) ↔ event (sites x.1 x.2) :=
      (eq_on_take hd.le hd1 P t A j hj' (by omega) _ (by rw [sites_len]; dsimp [n]; omega)).symm
    have bd := cond event
    simp only [eq'] at bd
    simp only [eq]
    exact bd.trans ((mul_le_mul_of_nonneg_left (pr j hj hj') Cpos.le).trans_eq (by ring))
  · intro x; rw [eq]; exact geometry d (1-d) 1 (by linarith) (by linarith) (BDC.Thinning.retained d P) t A (8*A) _

end BDC.CoreCondition
