import BDC.Claims
import BDC.RetainedBounds

/-! TIT §IV. Align arbitrary starting words and arbitrary test words with the
block grid by summing unspecified bits. Constants are uniform across phases. -/
namespace BDC.CyclicGeometry
open BDC.Cylinders BDC.Claims BDC.ShiftAverage BDC.Source BDC.Thinning
open scoped ENNReal BigOperators
noncomputable section

structure System (P : Family) where
  h : ℕ
  positive : 0 < h
  phases : Fin h → Family
  consistent : ∀ i, OneSided (mass (phases i))
  move : ∀ i w, shiftOp (mass (phases i)) w = mass (phases ⟨(i.val+1)%h,Nat.mod_lt _ positive⟩) w
  average : ∀ w, mass P w = (∑ i, mass (phases i) w) / h
  G : ℕ
  divisible : h ∣ G
  c : ℝ
  C : ℝ
  lower_pos : 0 < c
  upper_pos : 0 < C
  aligned : ∀ i, AlignedBounds (phases i) h G c C

theorem system_exists (P : Family) (hP : CyclicComparison P) : Nonempty (System P) := by
  classical
  obtain ⟨h,hpos,phase,one,move,avg,bounds⟩ := hP
  choose g c C hc hcC hb using bounds
  let : Nonempty (Fin h) := ⟨⟨0,hpos⟩⟩
  let lo := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset (Fin h)).Nonempty) c
  let up := ∑ i, C i
  have lg i : lo ≤ c i := Finset.inf'_le _ (Finset.mem_univ i)
  have ug i : C i ≤ up := Finset.single_le_sum (fun j _ => (hc j).le.trans (hcC j)) (Finset.mem_univ i)
  let G := h * (∑ i, g i)
  have size (i) : g i ≤ G := (Finset.single_le_sum (fun j _ => Nat.zero_le (g j)) (Finset.mem_univ i)).trans
    (Nat.le_mul_of_pos_left _ hpos)
  refine ⟨⟨h,hpos,phase,one,move,avg,G,dvd_mul_right ..,lo,up,
    (Finset.lt_inf'_iff _).mpr (fun i _ => hc i),(hc (⟨0,hpos⟩)).trans_le ((hcC _).trans (ug _)),?_⟩⟩
  intro i j hj hd u v hu hv
  obtain ⟨a,b⟩ := hb i j ((size i).trans hj) hd u v hu hv
  have mp : 0 ≤ mass (phase i) u * mass (phase i) v := mul_nonneg (phase i u).property.1 (phase i v).property.1
  constructor
  · rw [mul_assoc] at a ⊢
    exact (mul_le_mul_of_nonneg_right (lg i) mp).trans a
  · rw [mul_assoc] at b ⊢
    exact b.trans (mul_le_mul_of_nonneg_right (ug i) mp)

namespace System
variable {P : Family} (S : System P)
def F (i : Fin S.h) := raw (S.phases i)

theorem nn (i : Fin S.h) (w : Word) : 0 ≤ mass (S.phases i) w := (S.phases i w).property.1

theorem right (i : Fin S.h) (w : Word) : S.F i (w++[false])+S.F i (w++[true])=S.F i w := by
  unfold F raw
  rw [← ENNReal.ofReal_add (S.nn i _) (S.nn i _), ← (S.consistent i).2.2]

theorem norm (i : Fin S.h) : S.F i [] = 1 := by simp [F,raw,(S.consistent i).1]

def advance (i : Fin S.h) (n : ℕ) : Fin S.h := ⟨(i.val+n)%S.h,Nat.mod_lt _ S.positive⟩

theorem skip_phase (i : Fin S.h) (n : ℕ) : skip n (S.F i) = S.F (S.advance i n) := by
  induction n with
  | zero =>
    have e : S.advance i 0 = i := Fin.ext (by simp [advance,Nat.mod_eq_of_lt i.isLt])
    rw [e]; rfl
  | succ n ih =>
    rw [← skip_comp_fun n 1,ih]
    funext w
    have e := S.move (S.advance i n) w
    rw [shift_apply] at e
    have next : (⟨((S.advance i n).val+1)%S.h,Nat.mod_lt _ S.positive⟩ : Fin S.h) = S.advance i (n+1) :=
      Fin.ext (by simp [advance,Nat.mod_add_mod,Nat.add_assoc])
    rw [next] at e
    simp only [skip_one,F,raw,← ENNReal.ofReal_add (S.nn _ _) (S.nn _ _),e]

theorem average_raw (w : Word) : (S.h : E) * raw P w = ∑ i, S.F i w := by
  have re : (S.h : ℝ) * mass P w = ∑ i, mass (S.phases i) w := by
    rw [S.average]; field_simp [show (S.h : ℝ) ≠ 0 by exact_mod_cast S.positive.ne']
  have en := congrArg ENNReal.ofReal re
  simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => S.nn i w),F,raw] using en

theorem phase_le (i : Fin S.h) (w : Word) : S.F i w ≤ (S.h:E) * raw P w := by
  rw [average_raw]
  exact Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ S.F j w)) (Finset.mem_univ i)

theorem pad (n : ℕ) : ∃ a : ℕ, a ≤ S.h ∧ S.h ∣ n+a := by
  let a := S.h - n%S.h
  refine ⟨a,Nat.sub_le ..,?_⟩
  have m := Nat.mod_add_div n S.h
  have lt := Nat.mod_lt n S.positive
  exact ⟨n/S.h+1,by dsimp [a]; rw [Nat.mul_add_one]; omega⟩

private theorem cmp_aligned (i : Fin S.h) (u v : Word) (hu : S.h ∣ u.length) (hv : S.h ∣ v.length) :
    ENNReal.ofReal S.c * S.F i u * S.F i v ≤ skip S.G (fun w => S.F i (u++w)) v ∧
      skip S.G (fun w => S.F i (u++w)) v ≤ ENNReal.ofReal S.C * S.F i u * S.F i v := by
  have e := S.aligned i S.G le_rfl S.divisible u v hu hv
  have repr : skip S.G (fun w => S.F i (u++w)) v = ENNReal.ofReal (joint (S.phases i) S.G u v) := by
    simp only [skip,F,raw_gap_eq,List.append_assoc]
  rw [repr]
  constructor
  · simpa only [F,raw,ENNReal.ofReal_mul S.lower_pos.le,
      ENNReal.ofReal_mul (mul_nonneg S.lower_pos.le (S.nn i u))] using ENNReal.ofReal_le_ofReal e.1
  · simpa only [F,raw,ENNReal.ofReal_mul S.upper_pos.le,
      ENNReal.ofReal_mul (mul_nonneg S.upper_pos.le (S.nn i u))] using ENNReal.ofReal_le_ofReal e.2

private theorem exact_mono_length (k : ℕ) (f g : Word → E)
    (h : ∀ z, z.length = k → f z ≤ g z) : exactSum k f ≤ exactSum k g := by
  rw [exactSum_fin,exactSum_fin]
  exact Finset.sum_le_sum (fun x _ => h _ (by simp))

private theorem skip_cons (F : Word → E) (hF : ∀ w, F (w++[false])+F (w++[true])=F w) (k : ℕ) (w : Word) :
    skip k F (w++[false]) + skip k F (w++[true]) = skip k F w := by
  simp only [skip,← exactSum_add,← List.append_assoc,hF]

private theorem cmp_left (i : Fin S.h) (u v : Word) (hu : S.h ∣ u.length) :
    ENNReal.ofReal S.c * S.F i u * S.F i v ≤ skip S.G (fun w => S.F i (u++w)) v ∧
      skip S.G (fun w => S.F i (u++w)) v ≤ ENNReal.ofReal S.C * S.F i u * S.F i v := by
  obtain ⟨a,_,da⟩ := S.pad v.length
  let X := skip S.G (fun w => S.F i (u++w))
  have cx := skip_cons (fun w => S.F i (u++w)) (fun w => by simpa only [← List.append_assoc] using S.right i (u++w)) S.G
  have cmp (z : Word) (hz : z.length = a) := S.cmp_aligned i u (v++z) hu
    (by simpa only [List.length_append,hz] using da)
  have low := exact_mono_length a _ _ (fun z hz => (cmp z hz).1)
  have high := exact_mono_length a _ _ (fun z hz => (cmp z hz).2)
  simp only [exactSum_smul,exactSum_right _ _ (S.right i),exactSum_right _ _ cx] at low high
  exact ⟨low,high⟩

/-- After a bounded number of discarded sites determined only by the past-word length,
each unaligned future word is compared with its law in the original phase. -/
theorem boundary_aligned (i : Fin S.h) (u : Word) :
    ∃ k : ℕ, k ≤ S.h+S.G ∧ S.h ∣ u.length+k ∧ ∀ v, ENNReal.ofReal S.c * S.F i u * S.F i v ≤
      skip k (fun w => S.F i (u++w)) v ∧
      skip k (fun w => S.F i (u++w)) v ≤ ENNReal.ofReal S.C * S.F i u * S.F i v := by
  obtain ⟨a,ha,da⟩ := S.pad u.length
  refine ⟨a+S.G,Nat.add_le_add_right ha _,by rw [← Nat.add_assoc]; exact dvd_add da S.divisible,fun v => ?_⟩
  have cmp (z : Word) (hz : z.length = a) := S.cmp_left i (u++z) v (by simpa only [List.length_append,hz] using da)
  have lo := exact_mono_length a _ _ (fun z hz => (cmp z hz).1)
  have up := exact_mono_length a _ _ (fun z hz => (cmp z hz).2)
  have side (c : E) : exactSum a (fun z => c * S.F i (u++z) * S.F i v) = c*S.F i u*S.F i v := by
    simp_rw [mul_right_comm c _ (S.F i v)]
    rw [exactSum_smul,exactSum_right _ _ (S.right i)]
  have mid : exactSum a (fun z => skip S.G (fun w => S.F i (u++z++w)) v) =
      skip (a+S.G) (fun w => S.F i (u++w)) v := by simp only [skip,exactSum_append,List.append_assoc]
  rw [side,mid] at lo
  rw [side,mid] at up
  exact ⟨lo,up⟩

theorem boundary (i : Fin S.h) (u : Word) :
    ∃ k : ℕ, k ≤ S.h+S.G ∧ ∀ v, ENNReal.ofReal S.c * S.F i u * S.F i v ≤
      skip k (fun w => S.F i (u++w)) v ∧
      skip k (fun w => S.F i (u++w)) v ≤ ENNReal.ofReal S.C * S.F i u * S.F i v := by
  obtain ⟨k,hk,_,b⟩ := S.boundary_aligned i u
  exact ⟨k,hk,b⟩

end System
end
end BDC.CyclicGeometry
