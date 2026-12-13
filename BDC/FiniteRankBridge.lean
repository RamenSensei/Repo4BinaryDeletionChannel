import BDC.CyclicBridge
import BDC.RateMixture

/-! TIT Theorem 2 is reduced to the cyclic case of Theorem 1 using actual path
probabilities, actual ergodic components, and the unmarked channel information rate. -/
namespace BDC.FiniteRankBridge
open BDC.PathLaw BDC.Cylinders BDC.Source BDC.InvariantRank BDC.ConditionalRank
open BDC.ErgodicLaw BDC.CyclicBridge BDC.Rate BDC.Claims MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section

theorem finite_rank_of_cyclic (exclusion : CyclicNonattainment) : FiniteRankNonattainment := by
  classical
  intro d hd hd1 P hp rank
  obtain ⟨s,hs⟩ := rank
  have van := (minorsVanish_iff_hankelRank_le s P).mpr hs
  obtain ⟨μ,hm⟩ := exists_path_law P hp
  let M := (μ : Measure Path)
  obtain ⟨F,_,pack,cover,parts⟩ := finite_ergodic_partition P hp s van M hm
  let : ∀ i : F, IsProbabilityMeasure (cond M i.val) := fun i => (parts _ i.2).1
  let Q (i : F) := law (cond M i.val)
  let w (i : F) := M.real i.val
  have st (i : F) : Stationary (Q i) := stationary_law _ (parts _ i.2).2.toMeasurePreserving
  have pos (i : F) : 0 < w i := lt_of_le_of_ne measureReal_nonneg
    ((measureReal_ne_zero_iff (measure_ne_top M _)).mpr (pack.piece _ i.2).positive).symm
  have cov : ∀ᵐ x ∂M, ∃ i : F, x ∈ i.val := by
    have e : (⋃ E ∈ F, E) =ᵐ[M] (univ : Set Path) := by simpa using cover
    filter_upwards [e] with x hx
    simpa using (show x ∈ ⋃ E ∈ F, E from hx.mpr trivial)
  have non : Nonempty F := by
    by_contra! h
    exact (NeZero.ne M) (by simpa using cov)
  have sum := partition_sum M (fun i : F => i.val) (fun i => (pack.piece _ i.2).measurable)
    (fun i j ne => pack.disjoint i.2 j.2 (Subtype.val_injective.ne ne)) cov
  have total : ∑ i, w i = 1 := by simpa [w] using (sum univ MeasurableSet.univ).symm
  have mix (u : Word) : mass P u = ∑ i, w i * mass (Q i) u := by
    have meas := measurable_wordAtom u
    have matchP : mass P u = M.real (wordAtom u) := by
      have m := hm _ u.get
      simpa only [← wordAtom_ofFn,List.ofFn_get,marginal,M] using m.symm
    rw [matchP,sum _ meas]
    apply Finset.sum_congr rfl
    intro i _
    change (M (i.val ∩ wordAtom u)).toReal = (M i.val).toReal * ((cond M i.val) (wordAtom u)).toReal
    rw [cond_apply (pack.piece _ i.2).measurable,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ← mul_assoc,mul_inv_cancel₀ (show (M i.val).toReal ≠ 0 from (pos i).ne'),one_mul]
  have strict (i : F) : rate d (Q i) < capacity d := by
    have rankQ : MinorsVanish s (Q i) := conditional_rank P hp s van M hm i.val (pack.piece _ i.2)
    exact exclusion d hd hd1 (Q i) (st i) (ergodic_cyclic (Q i) (st i) s rankQ (cond M i.val)
      (matches_law _) (parts _ i.2).2)
  calc
    _ ≤ ∑ i, w i * rate d (Q i) := RateMixture.rate_blend_le hd.le hd1.le P hp Q st w (fun i => (pos i).le) mix
    _ < ∑ i, w i * capacity d := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => mul_lt_mul_of_pos_left (strict i) (pos i))
    _ = _ := by rw [← Finset.sum_mul,total,one_mul]

end
end BDC.FiniteRankBridge
