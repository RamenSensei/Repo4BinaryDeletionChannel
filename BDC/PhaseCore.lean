import BDC.CoreCondition
import BDC.CyclicMean

/-! Conditional finite masked-side probabilities on an aligned raw-grid cell. -/
namespace BDC.PhaseCore
open BDC.Channel BDC.Information BDC.Localization BDC.MaskWindow BDC.CoreWindow BDC.CoreCondition
open BDC.CyclicGeometry BDC.CyclicMean BDC.Source
open BDC.Cylinders (Stationary Family)

theorem atom_le {P : Family} (S : System P) (i : Fin S.h) (w : Word) :
    BDC.Cylinders.mass (S.phases i) w ≤ S.h*BDC.Cylinders.mass P w := by
  rw [S.average,mul_div_cancel₀ _ (by exact_mod_cast S.positive.ne' : (S.h:ℝ)≠0)] 
  exact Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => S.nn j w) (Finset.mem_univ _)

theorem aligned_mass {d r : ℝ} (hdr : d+r=1) {P : Family} (S : System P) (i : Fin S.h)
    (t g k tail : Nat) (align : S.h∣t+g) (v : Raw k) :
    mass (maskLaw (marginal (S.phases i) (t+g+k+tail)) d r) (fun z => core (t+g) k v (sites z.1 z.2)) =
      marginal (S.phases i) k v := by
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
  have pre := aligned_prefix S i align (List.ofFn v)
  rw [sum_pair] at pre
  simpa only [List.ofFn_fin_append,marginal] using pre

theorem aligned_side {d r : ℝ} (hd : 0≤d) (hr : 0≤r) (hdr : d+r=1) {P : Family}
    (S : System P) (i : Fin S.h) (t g k tail : Nat) (ht : S.h∣t) (hg : S.h∣g) (hk : S.h∣k)
    (gsize : S.G≤g) (v : Raw k) (hv : 0<marginal (S.phases i) k v) (F : Sites → Prop) :
    let w := maskLaw (marginal (S.phases i) (t+g+k+tail)) d r
    let W := fun z => core (t+g) k v (sites z.1 z.2)
    mass (givenCore w W) (fun z => F ((sites z.1 z.2).take t)) ≤
      (S.C*S.h)*mass (maskLaw (marginal P t) d r) (fun z => F (sites z.1 z.2)) := by
  classical
  dsimp only
  rw [givenCore_mass,aligned_mass hdr S i t g k tail (dvd_add ht hg) v,div_le_iff₀ hv,
    event_mass d r (S.phases i) (fun s => core (t+g) k v s ∧ F (s.take t)),event_mass d r P F]
  have eq (s : Sites) : ind (core (t+g) k v s ∧ F (s.take t)) =
      (if raw ((s.drop (t+g)).take k)=List.ofFn v then ind (F (s.take t)) else 0) := by
    by_cases h : core (t+g) k v s <;> simp [ind,core] at h ⊢ <;> simp [h]
  change E d r (S.phases i) _ (fun s => ind (core (t+g) k v s ∧ F (s.take t))) ≤
    (S.C*S.h)*E d r P _ (fun s => ind (F s))*marginal (S.phases i) k v
  simp_rw [eq]
  rw [core_weight_of_suffix hdr (S.phases i) (BDC.Sliding.suffix_total _ (S.consistent i)) t g k tail v (fun s => ind (F s))]
  unfold E
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum; intro x _
  have bound := (S.aligned i g gsize hg (List.ofFn x) (List.ofFn v) (by simpa using ht) (by simpa using hk)).2
  have sm := atom_le S i (List.ofFn x)
  have pn : 0≤maskAvg d r x (fun s => ind (F s)) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (weight_nonneg hd hr _) (by dsimp only [ind];split <;> norm_num)
  have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sm S.upper_pos.le) (S.nn i (List.ofFn v))
  exact (mul_le_mul_of_nonneg_right (bound.trans b) pn).trans_eq (by unfold marginal; ring)

end BDC.PhaseCore
