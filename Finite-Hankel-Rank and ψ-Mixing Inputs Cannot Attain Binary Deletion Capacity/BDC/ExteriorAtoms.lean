import BDC.TwoSided
import BDC.PathJoint
import BDC.Buffers

/-! Exact two- and three-interval probabilities for an integer-indexed path. -/
namespace BDC.ExteriorAtoms
open BDC.Cylinders BDC.Source BDC.TwoSided BDC.InvariantRank BDC.Information MeasureTheory Set
noncomputable section

def word (s : ℤ) (w : Word) : Set Path := ray s ⁻¹' wordAtom w

theorem word_ofFn (s : ℤ) {n : ℕ} (a : Raw n) : word s (List.ofFn a) = TwoSided.atom s a := by
  rw [word,wordAtom_ofFn];rfl

theorem measurable_word (s : ℤ) (w : Word) : MeasurableSet (word s w) :=
  (measurable_wordAtom w).preimage (continuous_ray _).measurable

private theorem offset (s : ℤ) (k : ℕ) (x : Path) : PathLaw.shift^[k] (ray s x) = ray (s+k) x := by
  funext i;rw [shift_iterate_apply];unfold ray;congr 1;omega

theorem word_append (s : ℤ) (u v : Word) :
    word s (u++v) = word s u ∩ word (s+u.length) v := by
  ext x
  change ray s x ∈ wordAtom (u++v) ↔ _
  rw [PathJoint.word_append]
  change _ ∧ PathLaw.shift^[u.length] (ray s x) ∈ wordAtom v ↔ _
  rw [offset];rfl

theorem single (μ : Measure Path) (P : Family)
    (mat : ∀ s n (a : Raw n), μ.real (TwoSided.atom s a)=marginal P n a) (s : ℤ) (w : Word) :
    μ.real (word s w)=mass P w := by
  simpa only [← word_ofFn,List.ofFn_get,marginal] using mat s w.length w.get

theorem pair_local (μ : Measure Path) [IsProbabilityMeasure μ] (P : Family)
    (s : ℤ) (mat : ∀ n (a : Raw n), μ.real (TwoSided.atom s a)=marginal P n a)
    (g : ℕ) (u v : Word) :
    μ.real (word s u ∩ word (s+u.length+g) v) = joint P g u v := by
  let ν := μ.map (ray s)
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (continuous_ray _).measurable.aemeasurable
  have law : BDC.ConditionalRank.law ν=P := by
    funext w;apply Subtype.ext
    change ν.real (wordAtom w) = mass P w
    rw [show ν=μ.map (ray s) from rfl,map_measureReal_apply (continuous_ray _).measurable (measurable_wordAtom _)]
    change μ.real (word s w) = mass P w
    simpa only [←word_ofFn,List.ofFn_get,marginal] using mat w.length w.get
  rw [← law,PathJoint.joint_eq_event,show ν=μ.map (ray s) from rfl,map_measureReal_apply (continuous_ray _).measurable
    ((measurable_wordAtom u).inter ((measurable_wordAtom v).preimage (PathLaw.measurable_shift.iterate _)))]
  congr 1;ext x
  change _ ∧ _ ↔ _ ∧ PathLaw.shift^[u.length+g] (ray s x) ∈ wordAtom v
  rw [offset,Nat.cast_add,← add_assoc];rfl

theorem pair (μ : Measure Path) [IsProbabilityMeasure μ] (P : Family)
    (mat : ∀ s n (a : Raw n), μ.real (TwoSided.atom s a)=marginal P n a)
    (s : ℤ) (g : ℕ) (u v : Word) :
    μ.real (word s u ∩ word (s+u.length+g) v) = joint P g u v :=
  pair_local μ P s (mat s) g u v

theorem three (μ : Measure Path) [IsProbabilityMeasure μ] (P : Family)
    (mat : ∀ s n (a : Raw n), μ.real (TwoSided.atom s a)=marginal P n a)
    (s : ℤ) (i j : ℕ) (u w v : Word) :
    μ.real (word s u ∩ word (s+u.length+i) w ∩ word (s+u.length+i+w.length+j) v) =
      triple P i j u w v := by
  classical
  let l := s+u.length+i
  let C (z : Raw j) := word s u ∩ word l (w++List.ofFn z++v)
  let E := word s u ∩ word l w ∩ word (l+w.length+j) v
  have form (z : Raw j) : C z = E ∩ TwoSided.atom (l+w.length) z := by
    simp only [C,E,word_append,List.length_append,List.length_ofFn,Nat.cast_add,←add_assoc,word_ofFn]
    ext x; simp only [mem_inter_iff];tauto
  have allC : E = ⋃ z, C z := by
    ext x
    simp only [form,mem_iUnion,mem_inter_iff]
    exact ⟨fun h => ⟨PathLaw.initial j (ray (l+w.length) x),h,rfl⟩,fun ⟨_,h,_⟩ => h⟩
  have dis : Pairwise fun a b => Disjoint (C a) (C b) := by
    intro a b hab;rw [form,form,Set.disjoint_left]
    exact fun x h k => hab (h.2.symm.trans k.2)
  change μ.real E=_
  rw [allC]
  calc
    _ = ∑ z, μ.real (C z) := by
      simpa only [Finset.mem_univ,Set.iUnion_true] using
        (measureReal_biUnion_finset (μ:=μ) (s:=Finset.univ) (f:=C)
          (fun a _ b _ hab => dis hab) (fun _ _ => (measurable_word _ _).inter (measurable_word _ _)))
    _ = _ := Finset.sum_congr rfl fun z _ => pair μ P mat s i u _

end
end BDC.ExteriorAtoms
