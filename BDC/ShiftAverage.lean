import BDC.HankelRank
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-! TIT Theorem 3 and ISIT §VII: varying one-sided sources with a common rank
    bound. Their initial coordinates need only satisfy the right consistency
    equations. The Cesàro average of the first n shifts preserves the rank bound
    and has a stationary subsequential limit. -/
namespace BDC.ShiftAverage

open BDC.Cylinders Matrix Submodule Set Filter
open scoped Topology
noncomputable section

/-- A normalized and consistent family of nonnegative one-sided cylinder masses. -/
def OneSided (f : Word → ℝ) : Prop :=
  f [] = 1 ∧ (∀ w, 0 ≤ f w) ∧ ∀ w, f w = f (w ++ [false]) + f (w ++ [true])

/-- Summing over the first raw bit is the shift pushforward on cylinders. -/
def shiftOp : (Word → ℝ) →ₗ[ℝ] (Word → ℝ) :=
  LinearMap.funLeft ℝ ℝ (List.cons false) + LinearMap.funLeft ℝ ℝ (List.cons true)

theorem shift_apply (f : Word → ℝ) (w : Word) :
    shiftOp f w = f (false :: w) + f (true :: w) := rfl

def shiftBy : Nat → (Word → ℝ) →ₗ[ℝ] (Word → ℝ)
  | 0 => LinearMap.id
  | t + 1 => shiftOp.comp (shiftBy t)

private theorem shifted_oneSided (f : Word → ℝ) (hf : OneSided f) : OneSided (shiftOp f) := by
  refine ⟨?_, fun w => add_nonneg (hf.2.1 _) (hf.2.1 _), ?_⟩
  · exact (hf.2.2 []).symm.trans hf.1
  · intro w
    have l := hf.2.2 (false :: w)
    have r := hf.2.2 (true :: w)
    simp only [shift_apply, List.cons_append] at *
    linarith

theorem shiftBy_oneSided (f : Word → ℝ) (hf : OneSided f) (n : Nat) : OneSided (shiftBy n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact shifted_oneSided _ ih

private theorem OneSided.le_one {f : Word → ℝ} (hf : OneSided f) (w : Word) : f w ≤ 1 := by
  induction w using List.reverseRecOn with
  | nil => exact hf.1.le
  | append_singleton w a ih =>
    apply le_trans _ ih
    rw [hf.2.2 w]
    cases a with
    | false => exact le_add_of_nonneg_right (hf.2.1 _)
    | true => exact le_add_of_nonneg_left (hf.2.1 _)

def averageOp (n : Nat) : (Word → ℝ) →ₗ[ℝ] (Word → ℝ) :=
  (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, shiftBy t

theorem average_apply (n : Nat) (f : Word → ℝ) (w : Word) :
    averageOp n f w = (∑ t ∈ Finset.range n, shiftBy t f w) / n := by
  simp [averageOp, LinearMap.sum_apply, Finset.sum_apply, div_eq_inv_mul]

theorem average_oneSided (n : Nat) (hn : 0 < n) (f : Word → ℝ) (hf : OneSided f) :
    OneSided (averageOp n f) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp [average_apply, (fun t => (shiftBy_oneSided f hf t).1), hn']
  · intro w
    rw [average_apply]
    exact div_nonneg (Finset.sum_nonneg fun t _ => (shiftBy_oneSided f hf t).2.1 w) (Nat.cast_nonneg _)
  · intro w
    simp only [average_apply, ← add_div, ← Finset.sum_add_distrib]
    apply congrArg (· / (n : ℝ))
    exact Finset.sum_congr rfl fun t _ => (shiftBy_oneSided f hf t).2.2 w

/-- The probability family of the first n shift-pushforwards averaged with equal weights. -/
def averaged (n : Nat) (hn : 0 < n) (f : Word → ℝ) (hf : OneSided f) : Family :=
  fun w => ⟨averageOp n f w, (average_oneSided n hn f hf).2.1 w, (average_oneSided n hn f hf).le_one w⟩

private theorem shiftBy_suffix (t : Nat) (f : Word → ℝ) (u v : Word) :
    shiftBy t (fun w => f (w ++ v)) u = shiftBy t f (u ++ v) := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih => exact congrArg₂ (· + ·) (ih (false :: u)) (ih (true :: u))

theorem average_hankelRank_le (n : Nat) (hn : 0 < n) (P : Family) (hf : OneSided (mass P)) :
    (hankelMatrix (averaged n hn (mass P) hf)).cRank ≤ (hankelMatrix P).cRank := by
  let H := hankelMatrix P
  have cols : (hankelMatrix (averaged n hn (mass P) hf)).col = (averageOp n) ∘ H.col := by
    funext v u
    change averageOp n (mass P) (u ++ v) = averageOp n (fun w => mass P (w ++ v)) u
    simp only [average_apply, shiftBy_suffix]
  rw [Matrix.cRank, cols, Set.range_comp, ← Submodule.map_span]
  exact rank_map_le _ _

/-- On each fixed cylinder, the signed shift defect telescopes exactly. -/
theorem shift_defect_identity (n : Nat) (f : Word → ℝ) (w : Word) :
    shiftOp (averageOp n f) w - averageOp n f w = (shiftBy n f w - f w) / n := by
  simp only [shift_apply, average_apply, ← add_div, ← sub_div, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply congrArg (· / (n : ℝ))
  exact Finset.sum_range_sub (fun t => shiftBy t f w) n

theorem shift_defect_bound (n : Nat) (f : Word → ℝ) (hf : OneSided f) (w : Word) :
    |shiftOp (averageOp n f) w - averageOp n f w| ≤ 1 / n := by
  rw [shift_defect_identity, abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  have hlo := (shiftBy_oneSided f hf n).2.1 w
  have hhi := (shiftBy_oneSided f hf n).le_one w
  have lf := hf.2.1 w
  have uf := hf.le_one w
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Starting along any lengths tending to infinity (in particular along a
    subsequence realizing a limsup), a further subsequence of shift averages
    converges to a stationary cylinder law with the same rank bound. -/
theorem exists_stationary_subseq (s : Nat) (P : Nat → Family)
    (hp : ∀ i, OneSided (mass (P i))) (hr : ∀ i, MinorsVanish s (P i))
    (lengths : Nat → Nat) (positive : ∀ i, 0 < lengths i) (hl : Tendsto lengths atTop atTop) :
    ∃ (Q : Family) (σ : Nat → Nat), StrictMono σ ∧ Stationary Q ∧ MinorsVanish s Q ∧
      Tendsto (fun j => averaged (lengths (σ j)) (positive _) (mass (P (σ j))) (hp _))
        atTop (𝓝 Q) := by
  let F (i : Nat) := averaged (lengths i) (positive i) (mass (P i)) (hp i)
  obtain ⟨Q, σ, mono, lim⟩ := CompactSpace.tendsto_subseq F
  have law (j : Nat) : OneSided (mass (F (σ j))) :=
    average_oneSided (lengths _) (positive _) (mass (P _)) (hp _)
  have coord (w : Word) : Tendsto (fun j => mass (F (σ j)) w) atTop (𝓝 (mass Q w)) :=
    (show Continuous (fun X : Family => mass X w) from
      continuous_subtype_val.comp (continuous_apply w)).continuousAt.tendsto.comp lim
  have rankQ : MinorsVanish s Q := (vanishing_minors_closed s).mem_of_tendsto lim
    (Eventually.of_forall fun j => (minorsVanish_iff_hankelRank_le s _).mpr <|
      (average_hankelRank_le _ (positive _) _ (hp _)).trans ((minorsVanish_iff_hankelRank_le s _).mp (hr _)))
  refine ⟨Q, σ, mono, ⟨?_, ?_, ?_⟩, rankQ, lim⟩
  · exact tendsto_nhds_unique (coord []) (tendsto_const_nhds.congr fun j => (law j).1.symm)
  · intro w
    have tend := (((coord (false :: w)).add (coord (true :: w))).sub (coord w)).abs
    have lim0 : Tendsto (fun j => 1 / (lengths (σ j) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp (hl.comp mono.tendsto_atTop)
    have h := le_of_tendsto_of_tendsto' tend lim0
      (fun j => shift_defect_bound (lengths (σ j)) (mass (P (σ j))) (hp _) w)
    exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))).symm
  · intro w
    exact tendsto_nhds_unique (coord w) (((coord (w ++ [false])).add
      (coord (w ++ [true]))).congr fun j => ((law j).2.2 w).symm)

end
end BDC.ShiftAverage
