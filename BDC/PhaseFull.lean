import BDC.PhaseCharge
import BDC.Estimator

/-! Any nearby finite raw core may be conditioned on, including when its endpoints
fall inside an aligned input block. The core cylinder is evaluated in the actual
phase at its first site. -/
namespace BDC.PhaseFull
open BDC.Channel BDC.Information BDC.Localization BDC.MaskWindow BDC.CoreWindow BDC.CoreCondition
open BDC.Source BDC.CyclicMean BDC.CyclicGeometry BDC.PhaseCore
open BDC.Cylinders (Stationary Family)

theorem joint_upper {P : Family} (S : System P) (i : Fin S.h) (u v : Word) (g : Nat)
    (hg : S.h+S.G≤g) :
    joint (S.phases i) g u v ≤ S.C*BDC.Cylinders.mass (S.phases i) u*
      BDC.Cylinders.mass (S.phases (S.advance i (u.length+g))) v := by
  open BDC.Thinning in
  obtain ⟨k,hk,align,bd⟩ := S.boundary_aligned i u
  let j := g-k
  have up : k+j=g := by dsimp [j];omega
  have index : S.advance i j = S.advance i (u.length+g) := by
    obtain ⟨m,hm⟩ := align
    have eq : i.val+(u.length+g) = (i.val+j)+S.h*m := by omega
    apply Fin.ext; simp only [System.advance,eq,Nat.add_mul_mod_self_left]
  have en :
      BDC.Thinning.skip g (fun w => S.F i (u++w)) v ≤
        ENNReal.ofReal S.C * S.F i u * S.F (S.advance i (u.length+g)) v := by
    have comp := BDC.Thinning.exactSum_mono j (fun z => (bd (z++v)).2)
    change BDC.Thinning.skip j (BDC.Thinning.skip k (fun w => S.F i (u++w))) v ≤ _ at comp
    rw [BDC.Thinning.skip_comp,up,BDC.Thinning.exactSum_smul] at comp
    change _ ≤ (ENNReal.ofReal S.C * S.F i u) * BDC.Thinning.skip j (S.F i) v at comp
    rwa [S.skip_phase,index] at comp
  have e : ENNReal.ofReal (joint (S.phases i) g u v) ≤
      ENNReal.ofReal (S.C*BDC.Cylinders.mass (S.phases i) u*BDC.Cylinders.mass (S.phases (S.advance i (u.length+g))) v) := by
    simpa only [BDC.Thinning.raw_gap_eq,BDC.Thinning.skip,System.F,BDC.Thinning.raw,List.append_assoc,
      ENNReal.ofReal_mul S.upper_pos.le, ENNReal.ofReal_mul (mul_nonneg S.upper_pos.le (S.nn i u))] using en
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg S.upper_pos.le (S.nn i u)) (S.nn _ v))).mp e

theorem core_probability {d r : ℝ} (hdr : d+r=1) {P : Family} (S : System P) (i : Fin S.h)
    (t g k tail : Nat) (v : Raw k) :
    mass (maskLaw (marginal (S.phases i) (t+g+k+tail)) d r) (fun z => core (t+g) k v (sites z.1 z.2)) =
      marginal (S.phases (S.advance i (t+g))) k v := by
  classical
  rw [event_mass d r (S.phases i) (core (t+g) k v)]
  have eq := core_weight_of_suffix hdr (S.phases i) (BDC.Sliding.suffix_total _ (S.consistent i))
    t g k tail v (fun _ => 1)
  have f (s : Sites) : ind (core (t+g) k v s) =
      (if raw ((s.drop (t+g)).take k)=List.ofFn v then (1:ℝ) else 0) := by
    by_cases h : core (t+g) k v s <;> simp [ind,core] at h ⊢ <;> simp [h]
  change E d r _ _ (fun s => ind (core (t+g) k v s)) = _
  simp_rw [f]
  rw [eq]
  simp only [maskAvg,mul_one,mask_total _ hdr,joint]
  have pre := alias_prefix S i (t+g) (List.ofFn v)
  rw [sum_pair] at pre
  simpa only [List.ofFn_fin_append,marginal] using pre

theorem side {d r : ℝ} (hd : 0≤d) (hr : 0≤r) (hdr : d+r=1) {P : Family}
    (S : System P) (i : Fin S.h) (t g k tail : Nat)
    (gsize : S.h+S.G≤g) (v : Raw k) (hv : 0<marginal (S.phases (S.advance i (t+g))) k v) (F : Sites → Prop) :
    let w := maskLaw (marginal (S.phases i) (t+g+k+tail)) d r
    let W := fun z => core (t+g) k v (sites z.1 z.2)
    mass (givenCore w W) (fun z => F ((sites z.1 z.2).take t)) ≤
      (S.C*S.h)*mass (maskLaw (marginal P t) d r) (fun z => F (sites z.1 z.2)) := by
  classical
  dsimp only
  rw [givenCore_mass,core_probability hdr S i t g k tail v,div_le_iff₀ hv,
    event_mass d r (S.phases i) (fun s => core (t+g) k v s ∧ F (s.take t)),event_mass d r P F]
  have eq (s : Sites) : ind (core (t+g) k v s ∧ F (s.take t)) =
      (if raw ((s.drop (t+g)).take k)=List.ofFn v then ind (F (s.take t)) else 0) := by
    by_cases h : core (t+g) k v s <;> simp [ind,core] at h ⊢ <;> simp [h]
  change E d r (S.phases i) _ (fun s => ind (core (t+g) k v s ∧ F (s.take t))) ≤
    (S.C*S.h)*E d r P _ (fun s => ind (F s))*marginal (S.phases (S.advance i (t+g))) k v
  simp_rw [eq]
  rw [core_weight_of_suffix hdr (S.phases i) (BDC.Sliding.suffix_total _ (S.consistent i)) t g k tail v (fun s => ind (F s))]
  unfold E
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum; intro x _
  have bound := joint_upper S i (List.ofFn x) (List.ofFn v) g gsize
  simp only [List.length_ofFn] at bound
  have sm := atom_le S i (List.ofFn x)
  have pn : 0≤maskAvg d r x (fun s => ind (F s)) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (weight_nonneg hd hr _) (by dsimp only [ind];split <;> norm_num)
  have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sm S.upper_pos.le) (S.nn (S.advance i (t+g)) (List.ofFn v))
  exact (mul_le_mul_of_nonneg_right (bound.trans b) pn).trans_eq (by unfold marginal; ring)

end BDC.PhaseFull
