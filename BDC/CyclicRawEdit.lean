import BDC.CyclicMean

/-! Exact buffered probabilities on a genuine cyclic phase. Only the
aligned window, buffers, and intervening words are shifted by multiples
of the raw period. No single-step stationarity of a phase is assumed. -/
namespace BDC.CyclicRawEdit
open BDC.Channel BDC.Information BDC.Source BDC.Rate BDC.Thinning BDC.RawGrid BDC.CoupledEdit
open BDC.Cylinders (Stationary Family mass)
open BDC.CyclicGeometry BDC.CyclicMean BDC.SupportEdit BDC.EditCost BDC.MeanScore
open scoped BigOperators
noncomputable section

theorem aligned_mass {P : Family} (S : System P) (i : Fin S.h) (n a L b : ℕ) (J : Word)
    (hn : n=a+L+J.length+L+b) (ha : S.h∣a) (hL : S.h∣L) :
    ∑ x ∈ event (S.phases i) n a L J, ref (S.phases i) n x = mass (S.phases i) J := by
  let T := S.phases i
  have h := filtered_projection T n a L b J hn (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  unfold triple joint
  have ends := BDC.Sliding.suffix_total _ (S.consistent i)
  have reduce (u : Raw a) :
      (∑ v : Raw b, ∑ t : Raw L, ∑ s : Raw L,
        mass T (List.ofFn u ++ List.ofFn s ++ (J ++ List.ofFn t ++ List.ofFn v))) =
      ∑ s : Raw L, mass T (List.ofFn u ++ (List.ofFn s ++ J)) := by
    rw [Finset.sum_comm]
    have inner (t : Raw L) :
        (∑ v : Raw b, ∑ s : Raw L, mass T (List.ofFn u ++ List.ofFn s ++ (J ++ List.ofFn t ++ List.ofFn v))) =
        ∑ s : Raw L, mass T ((List.ofFn u ++ List.ofFn s ++ J) ++ List.ofFn t) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      simpa only [List.append_assoc] using ends b ((List.ofFn u ++ List.ofFn s ++ J) ++ List.ofFn t)
    simp_rw [inner]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _
    simpa only [List.append_assoc] using ends L (List.ofFn u ++ List.ofFn s ++ J)
  simp_rw [reduce]
  rw [Finset.sum_comm]
  simp only [T,aligned_prefix S i ha,aligned_prefix S i hL]

private theorem triple_cmp {P : Family} (S : System P) (i : Fin S.h) (L : ℕ)
    (hL : S.h∣L) (hG : S.G≤L) (u j v : Word)
    (hu : S.h∣u.length) (hj : S.h∣j.length) (hv : S.h∣v.length) :
    let T := S.phases i
    (S.c^2/S.C)*mass T j*joint T (L+(j.length+L)) u v ≤ triple T L L u j v ∧
    triple T L L u j v ≤ (S.C^2/S.c)*mass T j*joint T (L+(j.length+L)) u v := by
  dsimp only
  let T := S.phases i
  have lin := S.aligned i L hG hL j v hj hv
  have all (z : Raw L) := S.aligned i L hG hL u (j++List.ofFn z++v) hu
    (by simpa only [List.length_append,List.length_ofFn] using dvd_add (dvd_add hj hL) hv)
  have tlo : S.c*mass T u*joint T L j v ≤ triple T L L u j v := by
    unfold triple joint
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun z _ => (all z).1)
  have tup : triple T L L u j v ≤ S.C*mass T u*joint T L j v := by
    unfold triple joint
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun z _ => (all z).2)
  have ed := S.aligned i (L+(j.length+L)) (by omega) (dvd_add hL (dvd_add hj hL)) u v hu hv
  have cp := S.lower_pos
  have up := S.upper_pos
  have mj := (T j).property.1
  constructor
  · calc
      _ ≤ (S.c^2/S.C)*mass T j*(S.C*mass T u*mass T v) :=
        mul_le_mul_of_nonneg_left ed.2 (mul_nonneg (div_nonneg (sq_nonneg _) up.le) mj)
      _ = S.c*mass T u*(S.c*mass T j*mass T v) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left lin.1 (mul_nonneg cp.le (T u).property.1)).trans tlo
  · calc
      _ ≤ S.C*mass T u*(S.C*mass T j*mass T v) :=
        tup.trans (mul_le_mul_of_nonneg_left lin.2 (mul_nonneg up.le (T u).property.1))
      _ = (S.C^2/S.c)*mass T j*(S.c*mass T u*mass T v) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ed.1 (mul_nonneg (div_nonneg (sq_nonneg _) cp.le) mj)

private theorem fiber {P : Family} (S : System P) (i : Fin S.h) (n a L b : ℕ) (J : Word)
    (hn : n = a+L+J.length+L+b) (ha : S.h∣a) (hb : S.h∣b) (hL : S.h∣L) (hJ : S.h∣J.length)
    (hG : S.G≤L) (e : Word × Word) :
    let T := S.phases i
    let E := fun x : Atom T n => outside a L J.length (List.ofFn x.val)
    (S.c^2/S.C)*mass T J*fiberMass (ref T n) Finset.univ E e ≤ fiberMass (ref T n) (event T n a L J) E e ∧
    fiberMass (ref T n) (event T n a L J) E e ≤ (S.C^2/S.c)*mass T J*fiberMass (ref T n) Finset.univ E e := by
  dsimp only
  let T := S.phases i
  let F (pair : Word × Word) : ℝ := if pair=e then 1 else 0
  have ht := filtered_projection T n a L b J hn F
  have he := outside_projection T n a L J.length b hn F
  have fm (A : Finset (Atom T n)) :
      fiberMass (ref T n) A (fun x => outside a L J.length (List.ofFn x.val)) e =
      ∑ x ∈ A, ref T n x * F (outside a L J.length (List.ofFn x.val)) := by simp [F,fiberMass,mul_ite]
  dsimp only [T] at fm ht he
  simp only [fm,ht,he,Finset.mul_sum]
  have Fp (x) : 0 ≤ F x := by dsimp [F]; split <;> norm_num
  have one (u : Raw a) (v : Raw b) := triple_cmp S i L hL hG (List.ofFn u) J (List.ofFn v)
    (by simpa only [List.length_ofFn] using ha) hJ (by simpa only [List.length_ofFn] using hb)
  constructor
  · exact Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (one u v).1 (Fp (List.ofFn u,List.ofFn v))))
  · exact Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (one u v).2 (Fp (List.ofFn u,List.ofFn v))))

theorem compared {P : Family} (S : System P) (i : Fin S.h) (n a L b : ℕ) (J K : Word)
    (hn : n = a+L+J.length+L+b) (ha : S.h∣a) (hb : S.h∣b) (hL : S.h∣L) (hJ : S.h∣J.length)
    (hG : S.G≤L) (len : J.length=K.length) (hne : J ≠ K) (hK : 0<mass (S.phases i) K) {θ ε : ℝ}
    (cap : θ*mass (S.phases i) J ≤ ε*mass (S.phases i) K) :
    Compared (ref (S.phases i) n) θ (S.C^2/S.c) (S.c^2/S.C) ε (cell (S.phases i) n a L J K) := by
  have hnK := len ▸ hn
  have j := aligned_mass S i n a L b J hn ha hL
  have k := aligned_mass S i n a L b K hnK ha hL
  constructor
  · apply Finset.disjoint_left.mpr
    intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (len.symm ▸ (Finset.mem_filter.mp h2).2))
  · simpa only [cell,k] using hK
  · simpa only [cell,j,k] using cap
  · intro e; simpa only [cell,j] using (fiber S i n a L b J hn ha hb hL hJ hG e).2
  · intro e; simpa only [cell,k,len] using (fiber S i n a L b K hnK ha hb hL (len ▸ hJ) hG e).1

theorem aligned_grid {T : Family} {k L p : ℕ} {J K : Word} (hl : p∣L) (hj : p∣J.length) {z} (hz : z ∈ cells T k L J K) :
    let w := J.length+2*L
    ∃ a b, z=cell T (k*w) a L J K ∧ k*w=a+L+J.length+L+b ∧ p∣a ∧ p∣b := by
  let w := J.length+2*L
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have hi' := List.mem_range.mp hi
  have dw : p∣w := dvd_add hj (dvd_mul_of_dvd_right hl _)
  refine ⟨i*w,(k-(i+1))*w,rfl,?_,dvd_mul_of_dvd_right dw _,dvd_mul_of_dvd_right dw _⟩
  have hs : i+1+(k-(i+1))=k := by omega
  calc
    _ = (i+1+(k-(i+1)))*w := by rw [hs]
    _ = _ := by dsimp [w]; ring

end
end BDC.CyclicRawEdit
