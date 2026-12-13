import BDC.ConditionalRank

/-! Separated word cylinders on paths agree with the manuscript's sum over all gap words. -/
namespace BDC.PathJoint
open BDC.PathLaw BDC.Cylinders BDC.Source BDC.InvariantRank BDC.ConditionalRank MeasureTheory Set
open scoped BigOperators
noncomputable section

theorem word_append (u v : Word) :
    wordAtom (u ++ v) = wordAtom u ∩ shift^[u.length] ⁻¹' wordAtom v := by
  have h := atom_append u.get v.get
  simpa only [← wordAtom_ofFn,List.ofFn_fin_append,List.ofFn_get] using h.symm

theorem joint_eq_event (ν : Measure Path) [IsProbabilityMeasure ν] (g : ℕ) (u v : Word) :
    joint (law ν) g u v = ν.real (wordAtom u ∩ shift^[u.length+g] ⁻¹' wordAtom v) := by
  classical
  let C (a : Fin g → Bool) := wordAtom (u ++ List.ofFn a ++ v)
  have form (a : Fin g → Bool) : C a = (wordAtom u ∩ shift^[u.length] ⁻¹' atom a) ∩
      shift^[u.length+g] ⁻¹' wordAtom v := by
    simp only [C,word_append,wordAtom_ofFn,List.length_append,List.length_ofFn]
  have split : (wordAtom u ∩ shift^[u.length+g] ⁻¹' wordAtom v) = ⋃ a, C a := by
    ext x
    simp only [Set.mem_iUnion,form,mem_inter_iff]
    refine ⟨fun h => ⟨initial g (shift^[u.length] x), ⟨h.1,rfl⟩,h.2⟩, fun ⟨_,h,k⟩ => ⟨h.1,k⟩⟩
  have dis : Pairwise (fun a b => Disjoint (C a) (C b)) := by
    intro a b hab
    rw [form,form,Set.disjoint_left]
    intro x h k
    exact hab (h.1.2.symm.trans k.1.2)
  change ∑ a, ν.real (C a) = _
  rw [split]
  symm
  simpa only [Finset.mem_univ,Set.iUnion_true] using
    (measureReal_biUnion_finset (μ := ν) (s := Finset.univ) (f := C)
      (fun a _ b _ hab => dis hab) (fun _ _ => measurable_wordAtom _))

end
end BDC.PathJoint
