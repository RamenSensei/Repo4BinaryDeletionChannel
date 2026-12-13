import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Hahn

/-! Continuity from above across a decreasing family of σ-algebras for the
maximal mass of a finite signed measure. Hahn positive sets supply a direct
proof and avoid assuming any rate of convergence in a reverse martingale. -/
namespace BDC.ReverseHahn
open MeasureTheory Set Filter Topology
open scoped MeasureTheory
noncomputable section

private theorem positive_set {α : Type*} [m : MeasurableSpace α] (η : SignedMeasure α)
    (a : MeasurableSpace α) (ha : a ≤ m) :
    ∃ P : Set α, MeasurableSet[a] P ∧
      (∀ B, MeasurableSet[a] B → B ⊆ P → 0 ≤ η B) ∧
      (∀ B, MeasurableSet[a] B → η B ≤ η P) := by
  let ξ := η.trim ha
  obtain ⟨P,hP,pos,neg⟩ := SignedMeasure.exists_compl_positive_negative ξ
  have p (B : Set α) (hB : MeasurableSet[a] B) (h : B ⊆ P) : 0 ≤ η B := by
    have := (VectorMeasure.restrict_le_restrict_iff _ _ hP).mp pos hB h
    simpa only [ξ,VectorMeasure.trim_measurableSet_eq ha hB,zero_apply] using this
  have q (B : Set α) (hB : MeasurableSet[a] B) (h : B ⊆ Pᶜ) : η B ≤ 0 := by
    have := (VectorMeasure.restrict_le_restrict_iff _ _ hP.compl).mp neg hB h
    simpa only [ξ,VectorMeasure.trim_measurableSet_eq ha hB,zero_apply] using this
  refine ⟨P,hP,p,fun B hB => ?_⟩
  have right := η.of_add_of_sdiff (ha _ (hP.inter hB)) (ha _ hP) inter_subset_left
  have left := η.of_add_of_sdiff (ha _ (hP.inter hB)) (ha _ hB) inter_subset_right
  have h₁ := p _ (hP.diff (hP.inter hB)) Set.sdiff_subset
  have h₂ := q _ (hB.diff (hP.inter hB)) (by intro x hx h; exact hx.2 ⟨h,hx.1⟩)
  linarith

private def window {α : Type*} (P : ℕ → Set α) (n k : ℕ) : Set α :=
  match k with
  | 0 => P n
  | k+1 => P n ∪ window P (n+1) k

/-- If all sets measurable in every σ-algebra have signed mass zero, then the
maximal signed mass of events measurable at stage n tends to zero. -/
theorem eventual_upper {α : Type*} [ambient : MeasurableSpace α] (η : SignedMeasure α)
    (a : ℕ → MeasurableSpace α) (dec : Antitone a) (sub : ∀ n, a n ≤ ambient)
    (vanish : ∀ B, (∀ n, MeasurableSet[a n] B) → η B = 0)
    (ε : ℝ) (hε : 0 < ε) : ∃ n, ∀ B, MeasurableSet[a n] B → η B < ε := by
  classical
  by_contra! h
  choose B hB large using h
  choose P hP pos maxP using fun n => positive_set η (a n) (sub n)
  have pval (n : ℕ) : ε ≤ η (P n) := (large n).trans (maxP n _ (hB n))
  have mw (n k : ℕ) : MeasurableSet[a n] (window P n k) := by
    induction k generalizing n with
    | zero => exact hP n
    | succ k ih => exact (hP n).union (dec (Nat.le_succ n) _ (ih _))
  have lower (n k : ℕ) : ε ≤ η (window P n k) := by
    induction k generalizing n with
    | zero => exact pval n
    | succ k ih =>
      let C := window P (n+1) k
      have mC : MeasurableSet[a n] C := dec (Nat.le_succ n) _ (mw _ _)
      have p := pos n (P n \ C) ((hP n).diff mC) Set.sdiff_subset
      have eq := η.of_union (Set.disjoint_sdiff_left : Disjoint (P n \ C) C)
        (sub n _ ((hP n).diff mC)) (sub n _ mC)
      rw [Set.sdiff_union_self] at eq
      change ε ≤ η (P n ∪ C)
      linarith [ih (n+1)]
  have increasing (n : ℕ) : Monotone (window P n) := by
    apply monotone_nat_of_le_succ
    intro k
    induction k generalizing n with
    | zero => exact subset_union_left
    | succ k ih => exact Set.union_subset_union_right _ (ih (n+1))
  let U (n : ℕ) := ⋃ k, window P n k
  have mu (n : ℕ) : MeasurableSet[a n] (U n) := MeasurableSet.iUnion (mw n)
  have decreasing : Antitone U := by
    apply antitone_nat_of_succ_le
    intro n
    apply Set.iUnion_subset
    intro k
    exact (show window P (n+1) k ⊆ window P n (k+1) from subset_union_right).trans
      (Set.subset_iUnion _ (k+1))
  have upper (n : ℕ) : ε ≤ η (U n) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      (η.tendsto_vectorMeasure_iUnion_atTop_nat (increasing n) (fun k => sub n _ (mw n k)))
      (Eventually.of_forall (lower n))
  have final : ε ≤ η (⋂ n, U n) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      (VectorMeasure.tendsto_vectorMeasure_iInter_atTop_nat decreasing (fun n => sub n _ (mu n)))
      (Eventually.of_forall upper)
  have tail (n : ℕ) : MeasurableSet[a n] (⋂ n, U n) := by
    rw [← decreasing.iInter_nat_add n]
    exact MeasurableSet.iInter (fun k => dec (Nat.le_add_left _ _) _ (mu (k+n)))
  rw [vanish _ tail] at final
  exact hε.not_ge final

/-- The convergence is uniform in all future events: the test event may vary with n. -/
theorem eventual_abs {α : Type*} [ambient : MeasurableSpace α] (η : SignedMeasure α)
    (a : ℕ → MeasurableSpace α) (dec : Antitone a) (sub : ∀ n, a n ≤ ambient)
    (vanish : ∀ B, (∀ n, MeasurableSet[a n] B) → η B = 0)
    (ε : ℝ) (hε : 0 < ε) : ∃ n, ∀ k ≥ n, ∀ B, MeasurableSet[a k] B → |η B| < ε := by
  obtain ⟨u,hu⟩ := eventual_upper η a dec sub vanish ε hε
  obtain ⟨l,hl⟩ := eventual_upper (-η) a dec sub (fun B hB => by simp [vanish B hB]) ε hε
  refine ⟨max u l,fun k hk B hB => abs_lt.mpr ⟨?_, hu B (dec ((le_max_left ..).trans hk) _ hB)⟩⟩
  have low := hl B (dec ((le_max_right ..).trans hk) _ hB)
  simpa only [neg_apply,neg_lt] using low

end
end BDC.ReverseHahn
