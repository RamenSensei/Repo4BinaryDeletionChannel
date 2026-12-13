import BDC.PhaseCore
import BDC.BothCharge
import BDC.CyclicSeam

/-! TIT V.4 and VI.C for old cuts in known compatible input phases. -/
namespace BDC.PhaseCharge
open BDC.Channel BDC.Information BDC.Localization BDC.MaskWindow BDC.ActualSeam
open BDC.Source BDC.SeamBound BDC.Cuts BDC.CoreCondition BDC.SeamLaw BDC.PhaseCore
open BDC.CyclicGeometry BDC.OldCharge BDC.RawGrid BDC.SupportEdit BDC.Probe BDC.FiniteMixing
open BDC.Cylinders (Stationary Family)
open Fin.NatCast

/-- Uniform in the phase, all four lengths, and the positive core atom. -/
theorem conditional_entropy {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P)
    (stages : Stages d hd1.le P) :
    ∃ D : ℝ, 0≤D ∧ ∀ (i : Fin S.h) (t g k tail : Nat), S.h∣t → S.h∣g → S.h∣k → S.G≤g →
      ∀ v : Raw k, 0<marginal (S.phases i) k v →
      let n := t+g+k+tail
      let w := maskLaw (marginal (S.phases i) n) d (1-d)
      let W := fun z => core (t+g) k v (sites z.1 z.2)
      conditionalCutEntropy (cutJoint (givenCore w W) (observe n) (fun z => cnt (sites z.1 z.2) t)) (t+1) ≤ D := by
  obtain ⟨A,B,ρ,_,hb,hρ,hu,stage⟩ := stages
  let C := S.C*S.h
  have Cpos : 0<C := mul_pos S.upper_pos (by exact_mod_cast S.positive)
  let D := Real.log 3 / Real.log 2 + ((8*A:Nat) + 7*(C*2+C*B/(1-ρ))/(1-ρ))
  have pos : 0≤D := by
    dsimp [D]
    have h1 : 0<1-ρ := by linarith
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    have := Real.log_pos (by norm_num : (1:ℝ)<3)
    positivity
  refine ⟨D,pos,fun i t g k tail hta hga hka hg v hv => ?_⟩
  let n := t+g+k+tail
  let w := maskLaw (marginal (S.phases i) n) d (1-d)
  let W := fun z : Raw n × Raw n => core (t+g) k v (sites z.1 z.2)
  have hW : mass w W = marginal (S.phases i) k v := aligned_mass (by ring) S i t g k tail (dvd_add hta hga) v
  have hn : ∀ x, 0 ≤ givenCore w W x := fun x => by
    unfold givenCore; split <;> first | exact div_nonneg (law_nonneg hd.le (by linarith) (S.phases i) n x) (hW.symm ▸ hv.le) | rfl
  have ht : ∑ x, givenCore w W x=1 := by
    have H := givenCore_mass w W (fun _ => True)
    simp only [and_true,div_self (hW.symm ▸ hv.ne')] at H; simpa [mass] using H
  let z (x : Raw n × Raw n) := truth (1-d) t A (sites x.1 x.2)
  let f (z : Raw n × BDC.Subadditivity.Out n) :=
    plan d (1-d) 1 (sub_nonneg.mpr hd1.le) (BDC.Thinning.retained d P) t A (List.ofFn z.1)
      (BDC.Subadditivity.word n z.2)
  have eq (x : Raw n × Raw n) : f (observe n x) = actualPlan d hd1.le P t A (sites x.1 x.2) := by
    simp only [f,observe_word,actualPlan,raw_sites]; rfl
  have cond := aligned_side hd.le (sub_nonneg.mpr hd1.le) (by ring) S i t g k tail hta hga hka hg v hv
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

theorem left {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P)
    (stages : Stages d hd1.le P) :
    ∃ D : ℝ, 0≤D ∧ ∀ (i : Fin S.h) (n t g tail : Nat) (J : Word), n=t+g+J.length+tail →
      S.h∣t → S.h∣g → S.h∣J.length → S.G≤g → 0 < BDC.Cylinders.mass (S.phases i) J →
      (∑ x : Raw n, if ((List.ofFn x).drop (t+g)).take J.length=J then marginal (S.phases i) n x * cutCost d (List.ofFn x) t else 0)
        ≤ D*BDC.Cylinders.mass (S.phases i) J := by
  classical
  obtain ⟨D,hD,cond⟩ := conditional_entropy hd hd1 S stages
  refine ⟨D,hD,fun i n t g tail J hn ht hga hk hg hJ => ?_⟩
  subst n
  let k := J.length
  let v : Raw k := J.get
  let n := t+g+k+tail
  let π := marginal (S.phases i) n
  let W (x : Raw n) := ((List.ofFn x).drop (t+g)).take k = J
  have ev (z : Raw n × Raw n) : core (t+g) k v (sites z.1 z.2) ↔ W z.1 := by
    simp [core,W,raw,List.map_take,List.map_drop,sites,List.map_ofFn,Function.comp_def,v]
  have eq : (fun z : Raw n × Raw n => core (t+g) k v (sites z.1 z.2)) = (fun z => W z.1) :=
    funext fun z => propext (ev z)
  have pw : mass π W = BDC.Cylinders.mass (S.phases i) J := by
    have e := aligned_mass (d:=d) (r:=1-d) (by ring) S i t g k tail (dvd_add ht hga) v
    rw [eq,raw_event (by ring)] at e
    simpa [π,n,marginal,v] using e
  have hv : 0 < marginal (S.phases i) k v := by simpa [marginal,v] using hJ
  have h := cond i t g k tail ht hga hk hg v hv
  change conditionalCutEntropy (cutJoint (givenCore (maskLaw π d (1-d)) _)
    (observe n) (fun z => cnt (sites z.1 z.2) t)) (t+1) ≤ D at h
  rw [eq,conditional_mask (by ring),whole_cost hd.le hd1.le n t (by dsimp [n]; omega)] at h
  · have hh := mul_le_mul_of_nonneg_right h hJ.le
    rw [Finset.sum_mul] at hh
    refine le_trans (le_of_eq ?_) hh
    apply Finset.sum_congr rfl; intro x _
    by_cases h : W x
    · change ((if W x then π x*cutCost d (List.ofFn x) t else 0)) = _
      rw [if_pos h,givenCore,if_pos h,pw]
      field_simp [hJ.ne']
    · change ((if W x then π x*cutCost d (List.ofFn x) t else 0)) = _
      simp [givenCore,h]
  · intro x; unfold givenCore; split <;> first | exact div_nonneg (marginal_nonneg (S.phases i) n x) (pw.symm ▸ hJ.le) | rfl

end BDC.PhaseCharge
