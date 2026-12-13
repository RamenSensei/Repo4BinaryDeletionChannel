import BDC.InvariantRank
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Probability.ConditionalProbability

/-! TIT §VII.A. An actual finite decomposition of the stationary path probability
into ergodic conditional probabilities, obtained by maximizing an invariant partition. -/
namespace BDC.ErgodicLaw
open BDC.PathLaw BDC.Cylinders BDC.InvariantRank MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section

structure Piece (μ : Measure Path) (E : Set Path) : Prop where
  measurable : MeasurableSet E
  invariant : shift ⁻¹' E = E
  positive : μ E ≠ 0

structure Packing (μ : Measure Path) (F : Finset (Set Path)) : Prop where
  piece : ∀ E ∈ F, Piece μ E
  disjoint : (F : Set (Set Path)).Pairwise Disjoint

private theorem insert_packing {μ : Measure Path} {F : Finset (Set Path)} {A : Set Path}
    (hF : Packing μ F) (hA : Piece μ A) (disj : ∀ B ∈ F, Disjoint A B) :
    ∃ G : Finset (Set Path), Packing μ G ∧ G.card = F.card+1 ∧ G = insert A F := by
  classical
  have hn : A ∉ F := by
    intro h
    exact hA.positive (by rw [disjoint_self.mp (disj A h)]; simp)
  refine ⟨insert A F,⟨?_,?_⟩, Finset.card_insert_of_notMem hn, rfl⟩
  · intro E hE
    rcases Finset.mem_insert.mp hE with rfl | h
    · exact hA
    · exact hF.piece _ h
  · intro x hx y hy hxy
    have hxx : x = A ∨ x ∈ F := Finset.mem_insert.mp hx
    have hyy : y = A ∨ y ∈ F := Finset.mem_insert.mp hy
    rcases hxx with rfl | hxf
    · rcases hyy with rfl | hyf
      · exact (hxy rfl).elim
      · exact disj _ hyf
    · rcases hyy with rfl | hyf
      · exact (disj _ hxf).symm
      · exact hF.disjoint hxf hyf hxy

private theorem split_contradiction {μ : Measure Path} {F : Finset (Set Path)}
    (hF : Packing μ F) (maximal : ∀ G, Packing μ G → G.card ≤ F.card)
    {A : Set Path} (hA : A ∈ F) {L R : Set Path} (hL : Piece μ L) (hR : Piece μ R)
    (lA : L ⊆ A) (rA : R ⊆ A) (lr : Disjoint L R) : False := by
  classical
  let F' := F.erase A
  have pk : Packing μ F' := ⟨fun B hB => hF.piece B (Finset.mem_of_mem_erase hB),
    hF.disjoint.mono (by intro B hB; exact Finset.mem_of_mem_erase hB)⟩
  have apart (B : Set Path) (hB : B ∈ F') : Disjoint A B :=
    hF.disjoint hA (Finset.mem_of_mem_erase hB) (Finset.ne_of_mem_erase hB).symm
  obtain ⟨G,hG,hg,rfl⟩ := insert_packing pk hL (fun B hB => (apart B hB).mono_left lA)
  obtain ⟨H,hH,hh,_⟩ := insert_packing hG hR (fun B hB => by
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact lr.symm
    · exact (apart B hB).mono_left rA)
  have := maximal H hH
  have hcard : F'.card+1 = F.card := Finset.card_erase_add_one hA
  omega

/-- All pieces have positive mass, their union has full mass, and on each piece
the normalized conditional *probability* is ergodic for the actual shift. -/
theorem finite_ergodic_partition (P : Family) (hp : Stationary P) (s : ℕ)
    (hs : MinorsVanish s P) (μ : Measure Path) [IsProbabilityMeasure μ] (hm : ∀ n, Matches P n μ) :
    ∃ F : Finset (Set Path), F.card ≤ s ∧ Packing μ F ∧ μ (⋃ E ∈ F, E)ᶜ = 0 ∧
      ∀ E ∈ F, IsProbabilityMeasure (cond μ E) ∧ Ergodic shift (cond μ E) := by
  classical
  have bound (F : Finset (Set Path)) (h : Packing μ F) : F.card ≤ s := by
    simpa using invariant_count_le P hp s hs μ hm (fun E : F => E.val)
      (fun E => (h.piece _ E.2).measurable) (fun E => (h.piece _ E.2).invariant)
      (fun i j hij => h.disjoint i.2 j.2 (Subtype.val_injective.ne hij))
      (fun E => ((measureReal_ne_zero_iff (measure_ne_top μ _)).mpr (h.piece _ E.2).positive))
  let p (n : ℕ) := ∃ F : Finset (Set Path), Packing μ F ∧ F.card = n
  have empty : p 0 := ⟨∅,⟨by simp,by simp⟩,rfl⟩
  obtain ⟨F,hF,hcard⟩ := Nat.findGreatest_spec (P := p) (Nat.zero_le s) empty
  have maximal (G : Finset (Set Path)) (hG : Packing μ G) : G.card ≤ F.card := by
    rw [hcard]
    exact Nat.le_findGreatest (bound G hG) ⟨G,hG,rfl⟩
  let U := ⋃ E ∈ F, E
  have uMeas : MeasurableSet U := F.measurableSet_biUnion (fun E h => (hF.piece _ h).measurable)
  have uInv : shift ⁻¹' U = U := by
    simp only [U,Set.preimage_iUnion]
    exact Set.iUnion_congr fun E => Set.iUnion_congr fun h => (hF.piece E h).invariant
  have cover : μ Uᶜ = 0 := by
    by_contra h
    have piece : Piece μ Uᶜ := ⟨uMeas.compl,by rw [Set.preimage_compl,uInv],h⟩
    obtain ⟨G,hG,hg,_⟩ := insert_packing hF piece (fun E hE => by
      exact disjoint_compl_left.mono_right (Set.subset_iUnion₂_of_subset E hE Subset.rfl))
    have := maximal G hG
    omega
  refine ⟨F,bound F hF,hF,cover,?_⟩
  intro E hE
  have pe := hF.piece E hE
  refine ⟨cond_isProbabilityMeasure pe.positive,?_⟩
  have pres : MeasurePreserving shift (μ.restrict E) (μ.restrict E) := by
    simpa only [pe.invariant] using (measurePreserving_shift P hp μ hm).restrict_preimage pe.measurable
  apply Ergodic.smul_measure (μ := μ.restrict E) _ ((μ E)⁻¹)
  refine ⟨pres,⟨?_⟩⟩
  intro A hA hAI
  have zero : μ (E ∩ A) = 0 ∨ μ (E ∩ Aᶜ) = 0 := by
    by_contra! h
    exact split_contradiction hF maximal hE
      ⟨pe.measurable.inter hA,by rw [Set.preimage_inter,pe.invariant,hAI],h.1⟩
      ⟨pe.measurable.inter hA.compl,by rw [Set.preimage_inter,pe.invariant,Set.preimage_compl,hAI],h.2⟩
      inter_subset_left inter_subset_left (disjoint_compl_right.mono inter_subset_right inter_subset_right)
  rw [eventuallyConst_set']
  rcases zero with h | h
  · left
    simpa [Measure.restrict_apply hA, inter_comm] using h
  · right
    simpa [Measure.restrict_apply hA.compl, inter_comm] using h

end
end BDC.ErgodicLaw
