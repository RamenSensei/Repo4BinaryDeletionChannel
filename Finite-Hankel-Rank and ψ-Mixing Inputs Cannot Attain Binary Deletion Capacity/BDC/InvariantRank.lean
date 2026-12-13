import BDC.PathLaw
import BDC.HankelRank
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! TIT §VII.A. Shift-invariant restrictions and the dimension of the predictive row space. -/
namespace BDC.InvariantRank
open BDC.Cylinders BDC.Source BDC.PathLaw MeasureTheory Set Submodule Filter Topology
open scoped BigOperators ENNReal symmDiff
noncomputable section

def row (P : Family) (u v : Word) : ℝ := mass P (u ++ v)
def rowSpace (P : Family) := span ℝ (range (row P))

theorem row_rank_le (P : Family) (s : ℕ) (hs : MinorsVanish s P) :
    Module.rank ℝ (rowSpace P) ≤ s := by
  classical
  by_contra! h
  have large : (↑(s+1) : Cardinal) ≤ Module.rank ℝ (rowSpace P) := by
    simpa only [Nat.cast_add_one] using Cardinal.natCast_add_one_le_iff.mpr h
  obtain ⟨r,hr⟩ := independent_generators (row P) (s+1) large
  let c : Word → Fin (s+1) → ℝ := Function.swap (row P ∘ r)
  have spans : span ℝ (range c) = ⊤ := span_flip_eq_top_iff_linearIndependent.mpr hr
  have enough : (↑(s+1) : Cardinal) ≤ Module.rank ℝ (span ℝ (range c)) := by
    rw [spans,rank_top,rank_fun']
    simp
  obtain ⟨v,hv⟩ := independent_generators c (s+1) enough
  exact Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_col
    (show LinearIndependent ℝ (hankelMinor P r v).col from hv)) (hs r v)

def wordAtom (w : Word) : Set Path := {x | ∀ i (hi : i < w.length), x i = w[i]}

theorem wordAtom_ofFn {n : ℕ} (a : Fin n → Bool) : wordAtom (List.ofFn a) = atom a := by
  ext x
  change (∀ i (hi : i < (List.ofFn a).length), x i = (List.ofFn a)[i]) ↔ initial n x = a
  constructor
  · intro h
    funext i
    simpa [initial] using h i (by simp)
  · intro h i hi
    have hi' : i < n := by simpa using hi
    simpa [initial] using congrFun h ⟨i,hi'⟩

theorem measurable_wordAtom (w : Word) : MeasurableSet (wordAtom w) := by
  simpa only [← wordAtom_ofFn,List.ofFn_get] using (clopen_atom w.get).isOpen.measurableSet

theorem shift_iterate_apply (n : ℕ) (x : Path) (i : ℕ) : shift^[n] x i = x (n+i) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply,ih,shift]; congr 1; omega

/-- Adjacent prefix and suffix atoms intersect in the atom of their concatenation. -/
theorem atom_append {m n : ℕ} (a : Fin m → Bool) (b : Fin n → Bool) :
    atom a ∩ shift^[m] ⁻¹' atom b = atom (Fin.append a b) := by
  ext x
  change (initial m x = a ∧ initial n (shift^[m] x) = b) ↔ initial (m+n) x = Fin.append a b
  constructor
  · rintro ⟨h,k⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [initial,Fin.append_left] using congrFun h j
    · simpa [initial,Fin.append_right,shift_iterate_apply] using congrFun k j
  · intro h
    exact ⟨funext (fun j => by simpa [initial,Fin.append_left] using congrFun h (Fin.castAdd n j)),
      funext (fun j => by
        simpa [initial,Fin.append_right,shift_iterate_apply] using congrFun h (Fin.natAdd m j))⟩

/-- Finite initial events are disjoint unions of their word atoms, also after
intersecting with an arbitrary measurable event. -/
theorem finite_event_mass (μ : Measure Path) [IsFiniteMeasure μ] {m : ℕ}
    (S : Finset (Fin m → Bool)) (T : Set Path) (hT : MeasurableSet T) :
    μ.real ((initial m ⁻¹' ↑S) ∩ T) = ∑ a ∈ S, μ.real (atom a ∩ T) := by
  classical
  have split : (initial m ⁻¹' (S : Set _)) ∩ T = ⋃ a ∈ S, atom a ∩ T := by
    ext x
    simp [atom, and_comm]
  rw [split,measureReal_biUnion_finset (μ := μ) _ (fun a _ => (clopen_atom a).isOpen.measurableSet.inter hT)]
  intro a _ b _ hab
  simpa only [inter_comm T,atom,Function.onFun] using
    (((Set.disjoint_singleton.mpr hab).preimage (initial m)).inter_left' T).inter_right' T

private theorem finite_event_future (P : Family) (μ : Measure Path) [IsProbabilityMeasure μ]
    (hm : ∀ n, Matches P n μ) {m : ℕ} (S : Finset (Fin m → Bool)) (w : Word) :
    μ.real ((initial m ⁻¹' ↑S) ∩ shift^[m] ⁻¹' wordAtom w) =
      ∑ a ∈ S, row P (List.ofFn a) w := by
  rw [finite_event_mass _ _ _ ((measurable_shift.iterate m) (measurable_wordAtom w))]
  apply Finset.sum_congr rfl
  intro a _
  have hw : wordAtom w = atom w.get := by rw [← wordAtom_ofFn,List.ofFn_get]
  rw [hw,atom_append,hm]
  simp [marginal,row]

private theorem diff_inter_bound (μ : Measure Path) [IsFiniteMeasure μ] {E C T : Set Path}
    (hE : MeasurableSet E) (hC : MeasurableSet C) (hT : MeasurableSet T) :
    |μ.real (C ∩ T) - μ.real (E ∩ T)| ≤ μ.real (E ∆ C) := by
  apply (abs_measureReal_sub_le_measureReal_symmDiff (hC.inter hT).nullMeasurableSet
    (hE.inter hT).nullMeasurableSet).trans
  rw [← Set.inter_symmDiff_distrib_right, symmDiff_comm C]
  exact measureReal_mono inter_subset_left

def restricted (μ : Measure Path) (E : Set Path) (w : Word) := μ.real (E ∩ wordAtom w)

/-- The unnormalized word law restricted to an invariant event is a member of the
original probability Hankel row space. The assertion holds for every measurable invariant event. -/
theorem restricted_mem (P : Family) (hp : Stationary P) (s : ℕ) (hs : MinorsVanish s P)
    (μ : Measure Path) [IsProbabilityMeasure μ] (hm : ∀ n, Matches P n μ)
    (E : Set Path) (hE : MeasurableSet E) (inv : shift ⁻¹' E = E) :
    restricted μ E ∈ rowSpace P := by
  classical
  have hRank := row_rank_le P s hs
  obtain ⟨r,hr⟩ := Cardinal.lt_aleph0.mp (hRank.trans_lt Cardinal.natCast_lt_aleph0)
  let : FiniteDimensional ℝ (rowSpace P) := Module.finite_of_rank_eq_nat hr
  have pres := measurePreserving_shift P hp μ hm
  have invn (n : ℕ) : shift^[n] ⁻¹' E = E := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ,Set.preimage_comp,ih,inv]
  obtain ⟨e,_,he,elim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose m S ha using fun i => approximate_event μ hE (show 0 < e i from he i)
  let f (i : ℕ) : Word → ℝ := ∑ a ∈ (S i).toFinset, row P (List.ofFn a)
  have mem (i : ℕ) : f i ∈ rowSpace P := Submodule.sum_mem _ (fun a _ => subset_span ⟨_,rfl⟩)
  apply (rowSpace P).closed_of_finiteDimensional.mem_of_tendsto (b := atTop) (f := f) _ (Eventually.of_forall mem)
  apply tendsto_pi_nhds.mpr
  intro w
  have bound (i : ℕ) : |f i w - restricted μ E w| ≤ e i := by
    let T := shift^[m i] ⁻¹' wordAtom w
    have hT : MeasurableSet T := (measurable_shift.iterate _) (measurable_wordAtom _)
    have hS : MeasurableSet (initial (m i) ⁻¹' S i) :=
      measurable_initial _ (Set.Finite.measurableSet (Set.toFinite _))
    have proba : μ.real (E ∩ T) = restricted μ E w := by
      have h := (pres.iterate (m i)).measureReal_preimage (hE.inter (measurable_wordAtom w)).nullMeasurableSet
      simpa only [Set.preimage_inter,invn,restricted,T] using h
    rw [← proba]
    simp only [f,Finset.sum_apply]
    rw [← finite_event_future P μ hm, Set.coe_toFinset]
    exact (diff_inter_bound μ hE hS hT).trans (ha i).le
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using squeeze_zero (fun i => abs_nonneg _) bound elim

/-- Restrictions to disjoint positive-measure sets give independent vectors of word masses. -/
theorem disjoint_independent {ι : Type} [Fintype ι] (μ : Measure Path) [IsFiniteMeasure μ]
    (E : ι → Set Path) (hmeas : ∀ i, MeasurableSet (E i))
    (hdisj : Pairwise (fun i j => Disjoint (E i) (E j))) (hpos : ∀ i, μ.real (E i) ≠ 0) :
    LinearIndependent ℝ (fun i => restricted μ (E i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have zero_word (w : Word) : ∑ i, c i * μ.real (wordAtom w ∩ E i) = 0 := by
    simpa [Finset.sum_apply,restricted,inter_comm] using congrFun hc w
  have zero_event {n : ℕ} (S : Finset (Fin n → Bool)) :
      ∑ i, c i * μ.real ((initial n ⁻¹' ↑S) ∩ E i) = 0 := by
    simp_rw [finite_event_mass _ _ _ (hmeas _),Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun a _ => by simpa only [wordAtom_ofFn] using zero_word (List.ofFn a)
  obtain ⟨e,_,he,elim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose n S happrox using fun j => approximate_event μ (hmeas k) (show 0 < e j from he j)
  let C (j : ℕ) := initial (n j) ⁻¹' S j
  have conv (i : ι) : Tendsto (fun j => μ.real (C j ∩ E i)) atTop (𝓝 (μ.real (E k ∩ E i))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    apply squeeze_zero (fun j => abs_nonneg _) _ elim
    intro j
    have hC : MeasurableSet (C j) := measurable_initial _ (Set.Finite.measurableSet (Set.toFinite _))
    exact (diff_inter_bound μ (hmeas _) hC (hmeas _)).trans (happrox j).le
  have all : Tendsto (fun j => ∑ i, c i * μ.real (C j ∩ E i)) atTop
      (𝓝 (∑ i, c i * μ.real (E k ∩ E i))) :=
    tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.mul (conv i))
  have z (j : ℕ) : ∑ i, c i * μ.real (C j ∩ E i) = 0 := by
    simpa only [C,Set.coe_toFinset] using zero_event (S j).toFinset
  simp only [z] at all
  have eq := tendsto_nhds_unique all (tendsto_const_nhds (x := (0 : ℝ)))
  rw [Finset.sum_eq_single k] at eq
  · exact (mul_eq_zero.mp (by simpa only [inter_self] using eq)).resolve_right (hpos k)
  · intro j _ hj
    simp [(hdisj (Ne.symm hj)).inter_eq]
  · simp

/-- At most s pairwise-disjoint invariant events have positive probability. -/
theorem invariant_count_le {ι : Type} [Fintype ι] (P : Family) (hp : Stationary P) (s : ℕ)
    (hs : MinorsVanish s P) (μ : Measure Path) [IsProbabilityMeasure μ] (hm : ∀ n, Matches P n μ)
    (E : ι → Set Path) (hmeas : ∀ i, MeasurableSet (E i))
    (hinv : ∀ i, shift ⁻¹' E i = E i)
    (hdisj : Pairwise (fun i j => Disjoint (E i) (E j))) (hpos : ∀ i, μ.real (E i) ≠ 0) :
    Fintype.card ι ≤ s := by
  let v (i : ι) : rowSpace P := ⟨restricted μ (E i),restricted_mem P hp s hs μ hm _ (hmeas i) (hinv i)⟩
  have hi : LinearIndependent ℝ v := LinearIndependent.of_comp (rowSpace P).subtype
    (disjoint_independent μ E hmeas hdisj hpos)
  have := hi.cardinal_le_rank.trans (row_rank_le P s hs)
  simpa only [Cardinal.mk_fintype, Nat.cast_le] using this

end
end BDC.InvariantRank
