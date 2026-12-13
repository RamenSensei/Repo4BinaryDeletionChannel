import BDC.ErgodicLaw

/-! Reconstruction and rank of the normalized ergodic components of a stationary bit process. -/
namespace BDC.ConditionalRank
open BDC.PathLaw BDC.Cylinders BDC.InvariantRank BDC.ErgodicLaw MeasureTheory ProbabilityTheory Set Submodule
open scoped ENNReal BigOperators
noncomputable section

def law (μ : Measure Path) [IsProbabilityMeasure μ] : Family := fun w =>
  ⟨μ.real (wordAtom w),measureReal_nonneg,by simp⟩

theorem matches_law (μ : Measure Path) [IsProbabilityMeasure μ] (n : ℕ) : Matches (law μ) n μ := by
  intro a
  change _ = μ.real (wordAtom (List.ofFn a))
  rw [wordAtom_ofFn]

theorem stationary_law (μ : Measure Path) [IsProbabilityMeasure μ]
    (pres : MeasurePreserving shift μ μ) : Stationary (law μ) := by
  have asList (w : Word) : wordAtom w = atom w.get := by rw [← wordAtom_ofFn,List.ofFn_get]
  have preCons (b : Bool) (w : Word) :
      wordAtom (b :: w) = {x : Path | x 0 = b} ∩ shift ⁻¹' wordAtom w := by
    ext x
    change (∀ i (hi : i < (b :: w).length), x i = (b :: w)[i]) ↔
      x 0 = b ∧ (∀ i (hi : i < w.length), shift x i = w[i])
    constructor
    · intro h
      exact ⟨h 0 (by simp),fun i hi => h (i+1) (by simpa using hi)⟩
    · rintro ⟨h,k⟩ (_|i) hi
      · exact h
      · exact k i (by simpa using hi)
  have last (w : Word) (b : Bool) : wordAtom (w ++ [b]) = atom (Fin.snoc w.get b) := by
    rw [← wordAtom_ofFn,List.ofFn_succ']
    simp only [Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append,List.ofFn_get]
  have em : wordAtom [] = univ := by ext x; simp [wordAtom]
  refine ⟨by change μ.real (wordAtom []) = 1; simp [em],fun w => ?_,fun w => ?_⟩
  · have split : shift ⁻¹' wordAtom w = wordAtom (false :: w) ∪ wordAtom (true :: w) := by
      ext x
      simp only [preCons,mem_union,mem_inter_iff,mem_ofPred_eq]
      cases x 0 <;> simp
    have apart : Disjoint (wordAtom (false :: w)) (wordAtom (true :: w)) := by
      rw [Set.disjoint_left]
      intro x h k
      rw [preCons] at h k
      exact Bool.false_ne_true (h.1.symm.trans k.1)
    change μ.real _ = μ.real _ + μ.real _
    rw [← pres.measureReal_preimage (measurable_wordAtom w).nullMeasurableSet,split,measureReal_union apart
      (measurable_wordAtom _)]
  · change μ.real _ = μ.real _ + μ.real _
    rw [last,last,asList,atom_snoc_split,measureReal_union (atom_snoc_disjoint _) (clopen_atom _).isOpen.measurableSet]

private theorem left_translate_mem (P : Family) {x : Word → ℝ} (hx : x ∈ rowSpace P) (u : Word) :
    (fun v => x (u ++ v)) ∈ rowSpace P := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    have eq : (fun v => row P a (u ++ v)) = row P (a ++ u) := by
      funext v; simp [row,List.append_assoc]
    rw [eq]
    exact subset_span ⟨_,rfl⟩
  | zero => exact (rowSpace P).zero_mem
  | add y z _ _ hy hz => exact (rowSpace P).add_mem hy hz
  | smul a y _ hy => exact (rowSpace P).smul_mem a hy

theorem conditional_rank (P : Family) (hp : Stationary P) (s : ℕ) (hs : MinorsVanish s P)
    (μ : Measure Path) [IsProbabilityMeasure μ] (hm : ∀ n, Matches P n μ)
    (E : Set Path) (hE : Piece μ E) :
    letI := cond_isProbabilityMeasure hE.positive
    MinorsVanish s (law (cond μ E)) := by
  classical
  let := cond_isProbabilityMeasure hE.positive
  let Q := law (cond μ E)
  have qrow (u : Word) : row Q u ∈ rowSpace P := by
    have restr := left_translate_mem P (restricted_mem P hp s hs μ hm E hE.measurable hE.invariant) u
    have eq : row Q u = ((μ E)⁻¹).toReal • (fun v => restricted μ E (u ++ v)) := by
      funext v
      change ((cond μ E) (wordAtom (u ++ v))).toReal = _ * (μ (E ∩ wordAtom (u ++ v))).toReal
      rw [cond_apply hE.measurable,ENNReal.toReal_mul]
    rw [eq]
    exact (rowSpace P).smul_mem _ restr
  intro r c
  by_contra hd
  have hr := Matrix.linearIndependent_rows_of_det_ne_zero hd
  let a (i : Fin (s+1)) : rowSpace P := ⟨row Q (r i),qrow _⟩
  let f : rowSpace P →ₗ[ℝ] (Fin (s+1) → ℝ) := (LinearMap.funLeft ℝ ℝ c).comp (rowSpace P).subtype
  have hi : LinearIndependent ℝ a := LinearIndependent.of_comp f hr
  have bad := hi.cardinal_le_rank.trans (row_rank_le P s hs)
  simp at bad

/-- The ergodic decomposition is an equality of measures, including events outside all finite windows. -/
theorem sum_conditionals {μ : Measure Path} [IsProbabilityMeasure μ] (F : Finset (Set Path))
    (pack : Packing μ F) (cover : μ (⋃ E ∈ F, E)ᶜ = 0) :
    μ = ∑ E ∈ F, μ E • cond μ E := by
  classical
  have full : (⋃ E ∈ F, E) =ᵐ[μ] (univ : Set Path) := by simpa using cover
  calc
    μ = μ.restrict (⋃ E ∈ F, E) := by rw [Measure.restrict_congr_set full,Measure.restrict_univ]
    _ = Measure.sum (fun E : F => μ.restrict E.val) :=
      by
      have eq : (⋃ E ∈ F, E) = ⋃ i : F, i.val := by ext x; simp
      rw [eq]
      exact Measure.restrict_iUnion (fun i j h => pack.disjoint i.2 j.2 (Subtype.val_injective.ne h))
        (fun i => (pack.piece _ i.2).measurable)
    _ = ∑ E ∈ F, μ.restrict E := by rw [Measure.sum_fintype,Finset.sum_coe_sort]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro E hE
      rw [ProbabilityTheory.cond,smul_smul,ENNReal.mul_inv_cancel (pack.piece E hE).positive (measure_ne_top μ E),one_smul]

end
end BDC.ConditionalRank
