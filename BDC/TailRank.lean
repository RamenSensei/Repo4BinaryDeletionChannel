import BDC.InvariantRank
import Mathlib.MeasureTheory.VectorMeasure.Basic

/-! The remote future of a finite-rank stationary binary process has at most
as many disjoint positive events as the word-Hankel rank. -/
namespace BDC.TailRank
open BDC.PathLaw BDC.Cylinders BDC.Source BDC.InvariantRank MeasureTheory Set Submodule
open scoped ENNReal BigOperators
noncomputable section

/-- A Borel event in every remote-future σ-algebra. -/
def TailEvent (E : Set Path) : Prop :=
  ∀ m : ℕ, ∃ B : Set Path, MeasurableSet B ∧ E = shift^[m] ⁻¹' B

theorem tail_measurable {E : Set Path} (h : TailEvent E) : MeasurableSet E := by
  obtain ⟨B,hB,e⟩ := h 0
  simpa only [Function.iterate_zero,Set.preimage_id_eq] using e ▸ ((measurable_shift.iterate 0) hB)

def wordTests : SignedMeasure Path →ₗ[ℝ] (Word → ℝ) where
  toFun ν := fun w => ν (wordAtom w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem wordTests_injective : Function.Injective wordTests := by
  intro ν η eq
  have hw (w : Word) : ν (wordAtom w) = η (wordAtom w) := congrFun eq w
  have hem : wordAtom [] = univ := by ext x; simp [wordAtom]
  apply VectorMeasure.ext_of_generateFrom (measurableCylinders fun _ : ℕ => Bool) _
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (by simpa only [hem] using hw [])
  intro C hC
  classical
  obtain ⟨n,S,rfl⟩ := finite_event hC
  have split : initial n ⁻¹' S = ⋃ a ∈ S.toFinset, atom a := by ext x; simp [atom]
  have dis : (S.toFinset : Set _).PairwiseDisjoint atom := fun _ _ _ _ h =>
    (Set.disjoint_singleton.mpr h).preimage (initial n)
  rw [split,ν.of_biUnion_finset dis (fun a _ => (clopen_atom a).isOpen.measurableSet),
    η.of_biUnion_finset dis (fun a _ => (clopen_atom a).isOpen.measurableSet)]
  exact Finset.sum_congr rfl fun a _ => by simpa only [wordAtom_ofFn] using hw (List.ofFn a)

def future (μ : Measure Path) [IsFiniteMeasure μ] (C : Set Path) (m : ℕ) : SignedMeasure Path :=
  ((μ.restrict C).map (shift^[m])).toSignedMeasure

theorem future_apply (μ : Measure Path) [IsFiniteMeasure μ] (C : Set Path) (m : ℕ)
    (B : Set Path) (hB : MeasurableSet B) : future μ C m B = μ.real (C ∩ shift^[m] ⁻¹' B) := by
  rw [future,Measure.toSignedMeasure_apply_measurable hB,map_measureReal_apply (measurable_shift.iterate m) hB,
    measureReal_restrict_apply ((measurable_shift.iterate m) hB),inter_comm]

/-- At every finite cut, future laws weighted by an event on its left belong to the same predictive row space. -/
theorem future_mem (P : Family) (μ : Measure Path) [IsProbabilityMeasure μ]
    (hm : ∀ n, Matches P n μ) {m : ℕ} (u : Word) (hlen : u.length ≤ m) :
    wordTests (future μ (wordAtom u) m) ∈ rowSpace P := by
  classical
  let S : Finset (Fin m → Bool) := Finset.univ.filter fun a =>
    ∀ i (hi : i < u.length), a ⟨i,lt_of_lt_of_le hi hlen⟩ = u[i]
  have eq : wordAtom u = initial m ⁻¹' (S : Set _) := by
    ext x; simp [wordAtom,S,initial]
  have repr : wordTests (future μ (wordAtom u) m) = ∑ a ∈ S, row P (List.ofFn a) := by
    funext w
    change future μ (wordAtom u) m (wordAtom w) = _
    rw [future_apply _ _ _ _ (measurable_wordAtom w),eq,finite_event_mass _ _ _
      ((measurable_shift.iterate m) (measurable_wordAtom w)),Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    have hw : wordAtom w = atom w.get := by rw [← wordAtom_ofFn,List.ofFn_get]
    rw [hw,atom_append,hm]
    simp [marginal,row]
  rw [repr]
  exact Submodule.sum_mem _ (fun a _ => subset_span ⟨_,rfl⟩)

/-- The finite-dimensional past/future bilinear form bounds the size of every disjoint family
of positive tail events. Tail events need not be invariant under any particular shift. -/
theorem tail_count_le (P : Family) (s : ℕ) (hs : MinorsVanish s P)
    (μ : Measure Path) [IsProbabilityMeasure μ] (hm : ∀ n, Matches P n μ) (k : ℕ)
    (E : Fin k → Set Path) (ht : ∀ i, TailEvent (E i))
    (hdisj : Pairwise (fun i j => Disjoint (E i) (E j))) (hpos : ∀ i, μ.real (E i) ≠ 0) :
    k ≤ s := by
  classical
  let test (w : Word) (i : Fin k) := restricted μ (E i) w
  have spans : span ℝ (range test) = ⊤ := span_flip_eq_top_iff_linearIndependent.mpr
    (disjoint_independent μ E (fun i => tail_measurable (ht i)) hdisj hpos)
  have enough : (↑k : Cardinal) ≤ Module.rank ℝ (span ℝ (range test)) := by
    rw [spans,rank_top,rank_fun']; simp
  obtain ⟨w,hi⟩ := independent_generators test k enough
  let m := Finset.univ.sup fun i => (w i).length
  choose B hB eq using fun i => ht i m
  let σ (i : Fin k) := future μ (wordAtom (w i)) m
  let evalB : SignedMeasure Path →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun ν j => ν (B j),map_add' := fun _ _ => rfl,map_smul' := fun _ _ => rfl }
  have eqσ : evalB ∘ σ = test ∘ w := by
    funext i j
    change future μ (wordAtom (w i)) m (B j) = μ.real (E j ∩ wordAtom (w i))
    rw [future_apply _ _ _ _ (hB j),← eq,inter_comm]
  have hσ : LinearIndependent ℝ σ := LinearIndependent.of_comp evalB (eqσ ▸ hi)
  have hr : LinearIndependent ℝ (wordTests ∘ σ) := hσ.map' wordTests (LinearMap.ker_eq_bot.mpr wordTests_injective)
  let v (i : Fin k) : rowSpace P := ⟨wordTests (σ i), future_mem _ _ hm _ (Finset.le_sup (f := fun j => (w j).length) (Finset.mem_univ i))⟩
  have hi' : LinearIndependent ℝ v := LinearIndependent.of_comp (rowSpace P).subtype hr
  have := hi'.cardinal_le_rank.trans (row_rank_le P s hs)
  simpa using this

end
end BDC.TailRank
