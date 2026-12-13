import BDC.TailRank
import BDC.ErgodicLaw

/-! The finite atomic remote-future algebra of a finite-rank stationary bit process. -/
namespace BDC.TailPartition
open BDC.PathLaw BDC.Cylinders BDC.TailRank MeasureTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section

theorem tail_compl {E : Set Path} (h : TailEvent E) : TailEvent Eᶜ := by
  intro m
  obtain ⟨B,hB,e⟩ := h m
  exact ⟨Bᶜ,hB.compl,by rw [e,Set.preimage_compl]⟩

theorem tail_inter {E C : Set Path} (h : TailEvent E) (k : TailEvent C) : TailEvent (E ∩ C) := by
  intro m
  obtain ⟨A,hA,e⟩ := h m
  obtain ⟨B,hB,f⟩ := k m
  exact ⟨A ∩ B, hA.inter hB,by rw [e,f,Set.preimage_inter]⟩

theorem tail_iUnion {ι : Type} [Countable ι] {E : ι → Set Path} (h : ∀ i, TailEvent (E i)) :
    TailEvent (⋃ i, E i) := by
  intro m
  choose B hB eq using fun i => h i m
  exact ⟨⋃ i, B i,MeasurableSet.iUnion hB,by simp only [Set.preimage_iUnion,eq]⟩

theorem tail_preimage {E : Set Path} (h : TailEvent E) : TailEvent (shift ⁻¹' E) := by
  intro m
  obtain ⟨B,hB,e⟩ := h m
  refine ⟨shift ⁻¹' B,measurable_shift hB,?_⟩
  rw [e,← Set.preimage_comp,← Set.preimage_comp]
  exact congrArg (fun f : Path → Path => f ⁻¹' B) (Function.Commute.self_iterate shift m).comp_eq.symm

structure TailPiece (μ : Measure Path) (E : Set Path) : Prop where
  tail : TailEvent E
  positive : μ E ≠ 0

structure TailPacking (μ : Measure Path) (F : Finset (Set Path)) : Prop where
  piece : ∀ E ∈ F, TailPiece μ E
  disjoint : (F : Set (Set Path)).Pairwise Disjoint

private theorem insert_packing {μ : Measure Path} {F : Finset (Set Path)} {A : Set Path}
    (hF : TailPacking μ F) (hA : TailPiece μ A) (disj : ∀ B ∈ F, Disjoint A B) :
    ∃ G : Finset (Set Path), TailPacking μ G ∧ G.card = F.card+1 ∧ G = insert A F := by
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
    (hF : TailPacking μ F) (maximal : ∀ G, TailPacking μ G → G.card ≤ F.card)
    {A : Set Path} (hA : A ∈ F) {L R : Set Path} (hL : TailPiece μ L) (hR : TailPiece μ R)
    (lA : L ⊆ A) (rA : R ⊆ A) (lr : Disjoint L R) : False := by
  classical
  let F' := F.erase A
  have pk : TailPacking μ F' := ⟨fun B hB => hF.piece B (Finset.mem_of_mem_erase hB),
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

/-- A partition of full probability into positive tail atoms. The atom alternative
is stated for every Borel tail event and includes equality modulo null sets. -/
structure Atoms (μ : Measure Path) (F : Finset (Set Path)) : Prop extends TailPacking μ F where
  cover : μ (⋃ E ∈ F, E)ᶜ = 0
  atom : ∀ E ∈ F, ∀ T, TailEvent T → μ (E ∩ T) = 0 ∨ μ (E ∩ Tᶜ) = 0

theorem exists_tail_atoms (P : Family) (s : ℕ) (hs : MinorsVanish s P)
    (μ : Measure Path) [IsProbabilityMeasure μ] (hm : ∀ n, Matches P n μ) :
    ∃ F : Finset (Set Path), F.card ≤ s ∧ Atoms μ F := by
  classical
  have bound (F : Finset (Set Path)) (h : TailPacking μ F) : F.card ≤ s := by
    let e := (Fintype.equivFin F).symm
    have := tail_count_le P s hs μ hm _ (fun i => (e i).val) (fun i => (h.piece _ (e i).2).tail)
      (fun i j hij => h.disjoint (e i).2 (e j).2 (Subtype.val_injective.ne (e.injective.ne hij)))
      (fun i => (measureReal_ne_zero_iff (measure_ne_top μ _)).mpr (h.piece _ (e i).2).positive)
    simpa using this
  let p (n : ℕ) := ∃ F : Finset (Set Path), TailPacking μ F ∧ F.card = n
  have empty : p 0 := ⟨∅,⟨by simp,by simp⟩,rfl⟩
  obtain ⟨F,hF,hcard⟩ := Nat.findGreatest_spec (P := p) (Nat.zero_le s) empty
  have maximal (G : Finset (Set Path)) (hG : TailPacking μ G) : G.card ≤ F.card := by
    rw [hcard]; exact Nat.le_findGreatest (bound G hG) ⟨G,hG,rfl⟩
  let U := ⋃ E ∈ F, E
  have uTail : TailEvent U := by
    have eq : U = ⋃ i : F, i.val := by ext x; simp [U]
    rw [eq]; exact tail_iUnion (fun i => (hF.piece _ i.2).tail)
  have cover : μ Uᶜ = 0 := by
    by_contra h
    obtain ⟨G,hG,hg,_⟩ := insert_packing hF ⟨tail_compl uTail,h⟩ (fun E hE => by
      exact disjoint_compl_left.mono_right (Set.subset_iUnion₂_of_subset E hE Subset.rfl))
    have := maximal G hG
    omega
  refine ⟨F,bound F hF,hF,cover,?_⟩
  intro E hE T ht
  by_contra! h
  exact split_contradiction hF maximal hE
    ⟨tail_inter (hF.piece _ hE).tail ht,h.1⟩ ⟨tail_inter (hF.piece _ hE).tail (tail_compl ht),h.2⟩
    inter_subset_left inter_subset_left (disjoint_compl_right.mono inter_subset_right inter_subset_right)

theorem ae_covered {μ : Measure Path} {F : Finset (Set Path)} (hF : Atoms μ F) :
    ∀ᵐ x ∂μ, ∃ i : F, x ∈ i.val := by
  have full : (⋃ E ∈ F, E) =ᵐ[μ] (univ : Set Path) := by simpa using hF.cover
  filter_upwards [full] with x hx
  simpa using (show x ∈ ⋃ E ∈ F, E from hx.mpr trivial)

/-- The shift acts as a permutation on positive tail atoms modulo null sets. -/
theorem exists_phase_permutation {μ : Measure Path} [IsProbabilityMeasure μ]
    (pres : MeasurePreserving shift μ μ) {F : Finset (Set Path)} (hF : Atoms μ F) :
    ∃ π : Equiv.Perm F, ∀ i : F, i.val =ᵐ[μ] shift ⁻¹' (π i).val := by
  classical
  have cov := ae_covered hF
  have covNext : ∀ᵐ x ∂μ, ∃ i : F, shift x ∈ i.val := pres.quasiMeasurePreserving.ae cov
  have exists_next (i : F) : ∃ j : F, μ (i.val ∩ shift ⁻¹' j.val) ≠ 0 := by
    by_contra! h
    have none : ∀ᵐ x ∂μ, ∀ j : F, x ∉ (i.val ∩ shift ⁻¹' j.val) :=
      ae_all_iff.mpr (fun j => by rw [ae_iff]; simpa only [not_not,Set.ofPred_mem_eq] using h j)
    apply (hF.piece _ i.2).positive
    have no : ∀ᵐ x ∂μ, x ∉ i.val := by
      filter_upwards [covNext,none] with x hx hn hi
      obtain ⟨j,hj⟩ := hx
      exact hn j ⟨hi,hj⟩
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using no
  choose f hf using exists_next
  have sub (i : F) : i.val ≤ᵐ[μ] shift ⁻¹' (f i).val := by
    rw [ae_le_set,Set.sdiff_eq]
    exact (hF.atom _ i.2 _ (tail_preimage (hF.piece _ (f i).2).tail)).resolve_left (hf i)
  have every : ∀ᵐ x ∂μ, ∀ i : F, x ∈ i.val → shift x ∈ (f i).val := ae_all_iff.mpr sub
  have sur : Function.Surjective f := by
    intro j
    by_contra! missing
    have no : ∀ᵐ x ∂μ, x ∉ shift ⁻¹' j.val := by
      filter_upwards [cov,every] with x hx move hj
      obtain ⟨i,hi⟩ := hx
      exact Set.disjoint_left.mp (hF.disjoint (f i).2 j.2 (Subtype.val_injective.ne (missing i))) (move i hi) hj
    have z : μ (shift ⁻¹' j.val) = 0 := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using no
    rw [pres.measure_preimage (tail_measurable (hF.piece _ j.2).tail).nullMeasurableSet] at z
    exact (hF.piece _ j.2).positive z
  have inj : Function.Injective f := (Finite.injective_iff_surjective).mpr sur
  refine ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun i => (sub i).antisymm ?_⟩
  filter_upwards [cov,every] with x hx move hxi
  obtain ⟨j,hj⟩ := hx
  have eq : f j = f i := by
    by_contra h
    exact Set.disjoint_left.mp (hF.disjoint (f j).2 (f i).2 (Subtype.val_injective.ne h)) (move j hj) hxi
  have ji := inj eq
  subst j
  exact hj

end
end BDC.TailPartition
