import BDC.CoreCondition
import BDC.IntervalEntropy

/-! Old whole-row seam charges for a supported core and an arbitrary trailing exterior. -/
namespace BDC.OldCharge
open BDC.Channel BDC.Information BDC.Localization BDC.MaskWindow BDC.ActualSeam
open BDC.Source BDC.SeamLaw BDC.CoreCondition BDC.RawGrid
open BDC.Cylinders (Stationary Family)

private theorem append_cost (d : ℝ) {a b : Nat} (u : Raw a) (v : Raw b) :
    cutCost d (List.ofFn (Fin.append u v)) a =
      conditionalCutEntropy (BDC.RowSplit.seamTable d (1-d) u v) (a+1) := by
  have H := BDC.RowSplit.row_entropy_split d (1-d) (by ring) u v
  have E := BDC.IntervalEntropy.cut_eq (d:=d) (List.ofFn u) (List.ofFn v)
  rw [← List.ofFn_fin_append,List.length_ofFn,BDC.IntervalEntropy.H_ofFn,BDC.IntervalEntropy.H_ofFn,
    BDC.IntervalEntropy.H_ofFn] at E
  linarith

/-- Every deletion mask fiber is weighted by its ordinary channel law. -/
theorem whole_cost {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (n t : Nat) (ht : t≤n)
    (π : Raw n → ℝ) (hp : ∀ x, 0≤π x) :
    conditionalCutEntropy (cutJoint (maskLaw π d (1-d)) (observe n) (fun z => cnt (sites z.1 z.2) t)) (t+1) =
      ∑ x, π x*cutCost d (List.ofFn x) t := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [raw_mixture d (1-d) hd (sub_nonneg.mpr hd1) t b π hp,sum_pair]
  simp only [append_cost]

theorem raw_event {n : Nat} {d r : ℝ} (hdr : d+r=1) (π : Raw n → ℝ) (W : Raw n → Prop) :
    mass (maskLaw π d r) (fun z => W z.1) = mass π W := by
  classical
  unfold mass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  by_cases h : W x <;> simp [h,maskLaw,← Finset.mul_sum,mask_total _ hdr]

theorem conditional_mask {n : Nat} {d r : ℝ} (hdr : d+r=1) (π : Raw n → ℝ) (W : Raw n → Prop) :
    givenCore (maskLaw π d r) (fun z => W z.1) = maskLaw (givenCore π W) d r := by
  classical
  funext z; unfold givenCore maskLaw
  by_cases h : W z.1
  · simp only [h,if_true]
    rw [show mass (fun z : Raw n × Raw n => π z.1 * maskWeight d r z.2) (fun z => W z.1) =
        mass π W from raw_event hdr π W]; ring
  · simp [h]

/-- Uniform left-boundary charge in bits. The event is the *old* raw core,
and the cost is computed on the whole pre-edit ordinary BDC row. -/
theorem left_charge {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family) (hP : Stationary P)
    (g₀ : Nat) {c C : ℝ} (hc : 0<c) (hc1 : c≤1) (hC : 1≤C) (bounds : ProductBounds P g₀ c C)
    (letters : ∀ b : Bool, 0 < BDC.Cylinders.mass P [b]) (hRate : 0 < BDC.Rate.rate d P) :
    ∃ D : ℝ, 0≤D ∧ ∀ (n t g tail : Nat) (J : Word), n=t+g+J.length+tail → g₀≤g → 0 < BDC.Cylinders.mass P J →
      (∑ x : Raw n, if ((List.ofFn x).drop (t+g)).take J.length=J then marginal P n x * cutCost d (List.ofFn x) t else 0)
        ≤ D*BDC.Cylinders.mass P J := by
  classical
  obtain ⟨D,hD,cond⟩ := conditioned_old_cut hd hd1 P hP g₀ hc hc1 hC bounds letters hRate
  refine ⟨D,hD,fun n t g tail J hn hg hJ => ?_⟩
  subst n
  let k := J.length
  let v : Raw k := J.get
  let n := t+g+k+tail
  let π := marginal P n
  let W (x : Raw n) := ((List.ofFn x).drop (t+g)).take k = J
  have ev (z : Raw n × Raw n) : core (t+g) k v (sites z.1 z.2) ↔ W z.1 := by
    simp [core,W,raw,List.map_take,List.map_drop,sites,List.map_ofFn,Function.comp_def,v]
  have eq : (fun z : Raw n × Raw n => core (t+g) k v (sites z.1 z.2)) = (fun z => W z.1) :=
    funext fun z => propext (ev z)
  have pw : mass π W = BDC.Cylinders.mass P J := by
    have e := core_mass (d:=d) (r:=1-d) (by ring) P hP t g k tail v
    rw [eq,raw_event (by ring)] at e
    simpa [π,n,marginal,v] using e
  have hv : 0 < marginal P k v := by simpa [marginal,v] using hJ
  have h := cond t g k tail hg v hv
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
  · intro x; unfold givenCore; split <;> first | exact div_nonneg (marginal_nonneg P n x) (pw.symm ▸ hJ.le) | rfl

end BDC.OldCharge
