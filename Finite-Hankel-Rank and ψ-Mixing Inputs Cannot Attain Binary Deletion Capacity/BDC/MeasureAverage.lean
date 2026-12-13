import BDC.Paper
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! TIT Theorem 3 and its total-variation estimate on complete path measures.
The total mass of the Jordan variation is the unhalved convention. -/
namespace BDC.MeasureAverage
open MeasureTheory Set Finset Filter
open BDC.PathLaw BDC.Cylinders BDC.Information BDC.Source BDC.Rate BDC.Claims
open scoped ENNReal NNReal
noncomputable section

variable {X : Type*} [MeasurableSpace X] (f : X→X) (hf : Measurable f)
  (μ : Measure X) [IsProbabilityMeasure μ]

private def iterateLaw (n : ℕ) : ProbabilityMeasure X :=
  ⟨μ.map f^[n],Measure.isProbabilityMeasure_map (hf.iterate n).aemeasurable⟩

/-- Uniform probability mixture of the first n shift images, from time 0 through n−1. -/
def average (n : ℕ) (hn : 0<n) : ProbabilityMeasure X where
  val := ((n:ℝ≥0)⁻¹) • Measure.sum (fun i : Fin n => (iterateLaw f hf μ i : Measure X))
  property := by
    constructor
    rw [Measure.smul_apply,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [measure_univ,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [ENNReal.smul_def,smul_eq_mul,←ENNReal.coe_natCast,←ENNReal.coe_mul]
    simp [hn.ne']

theorem average_real (n : ℕ) (hn : 0<n) (E : Set X) (hE : MeasurableSet E) :
    (average f hf μ n hn : Measure X).real E =
      (∑ i ∈ range n, (μ.map f^[i]).real E)/n := by
  change (((n:ℝ≥0)⁻¹) • Measure.sum (fun i : Fin n => (iterateLaw f hf μ i:Measure X))).real E = _
  rw [measureReal_nnreal_smul_apply,Measure.real,Measure.sum_apply _ hE,tsum_fintype,
    ENNReal.toReal_sum (fun (i : Fin n) _=>measure_ne_top (iterateLaw f hf μ i.val:Measure X) E)]
  rw [←Fin.sum_univ_eq_sum_range];simp only [NNReal.coe_inv,NNReal.coe_natCast,div_eq_inv_mul];rfl

/-- Exact telescope on every measurable set, for an arbitrary measurable map. -/
theorem event_identity (n : ℕ) (hn : 0<n) (E : Set X) (hE : MeasurableSet E) :
    ((average f hf μ n hn : Measure X).map f).real E-(average f hf μ n hn : Measure X).real E =
      ((μ.map f^[n]).real E-μ.real E)/n := by
  rw [map_measureReal_apply hf hE,average_real _ _ _ _ _ _ (hf hE),average_real _ _ _ _ _ _ hE,←sub_div,←sum_sub_distrib]
  have next (i : ℕ) : (μ.map f^[i]).real (f ⁻¹' E)=(μ.map f^[i+1]).real E := by
    rw [←map_measureReal_apply hf hE,Measure.map_map hf (hf.iterate i),← Function.iterate_succ']
  simp_rw [next]
  rw [sum_range_sub (fun i => (μ.map f^[i]).real E)]
  simp

/-- The probability convention, taking the largest absolute discrepancy of an event. -/
theorem event_bound (n : ℕ) (hn : 0<n) (E : Set X) (hE : MeasurableSet E) :
    |((average f hf μ n hn : Measure X).map f).real E-(average f hf μ n hn : Measure X).real E| ≤ 1/n := by
  rw [event_identity _ _ _ _ _ _ hE,abs_div,abs_of_nonneg (Nat.cast_nonneg _ : 0≤(n:ℝ))]
  have := Measure.isProbabilityMeasure_map (μ:=μ) (hf.iterate n).aemeasurable
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have a : (μ.map f^[n]).real E ≤ 1 := measureReal_le_one
  have b : μ.real E ≤ 1 := measureReal_le_one
  have c : 0≤(μ.map f^[n]).real E := measureReal_nonneg
  have e : 0≤μ.real E := measureReal_nonneg
  rw [abs_le];constructor <;> linarith

/-- The unhalved total-variation norm of the signed one-step defect is at most 2/n. -/
theorem total_variation (n : ℕ) (hn : 0<n) :
    let ν := (average f hf μ n hn : Measure X)
    let : IsProbabilityMeasure (ν.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
    ( (ν.map f).toSignedMeasure-ν.toSignedMeasure ).totalVariation.real univ ≤ 2/n := by
  let ν := (average f hf μ n hn : Measure X)
  let ξ := μ.map f^[n]
  let : IsProbabilityMeasure ξ := Measure.isProbabilityMeasure_map (hf.iterate n).aemeasurable
  let : IsProbabilityMeasure (ν.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  let δ := (ν.map f).toSignedMeasure-ν.toSignedMeasure
  change δ.totalVariation.real univ ≤ _
  have tel : δ=(n:ℝ)⁻¹ • (ξ.toSignedMeasure-μ.toSignedMeasure) := by
    ext E hE
    simp only [δ,sub_apply,Measure.toSignedMeasure_apply_measurable hE,smul_apply,smul_eq_mul]
    exact (event_identity f hf μ n hn E hE).trans (by rw [div_eq_inv_mul])
  rw [SignedMeasure.totalVariation_eq_variation,tel,VectorMeasure.variation_smul,measureReal_nnreal_smul_apply]
  have le : (ξ.toSignedMeasure-μ.toSignedMeasure).variation ≤ ξ+μ := by
    simpa only [Measure.variation_toSignedMeasure] using
      (VectorMeasure.variation_sub_le (μ:=ξ.toSignedMeasure) (ν:=μ.toSignedMeasure))
  have mass : (ξ.toSignedMeasure-μ.toSignedMeasure).variation.real univ ≤ 2 := calc
    _ ≤ (ξ+μ).real univ := ENNReal.toReal_mono (measure_ne_top _ _) (le univ)
    _ = _ := by rw [measureReal_add_apply];simp;norm_num
  rw [coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left mass (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) n))


/-- The probability-measure average has exactly the cylinder coordinates
used for the rank-preserving averages in the proof of Theorem 3. -/
theorem matches_average (ρ : Measure PathLaw.Path) [IsProbabilityMeasure ρ]
    (n : ℕ) (hn : 0<n) :
    ConditionalRank.law (average PathLaw.shift measurable_shift ρ n hn) =
      ShiftAverage.averaged n hn (mass (ConditionalRank.law ρ)) (CyclicBridge.onesided_law ρ) := by
  let ξ (k : ℕ) := iterateLaw PathLaw.shift measurable_shift ρ k
  have move (k : ℕ) : MeasurePreserving PathLaw.shift (ξ k) (ξ (k+1)) := by
    refine ⟨measurable_shift,?_⟩
    change (ρ.map PathLaw.shift^[k]).map PathLaw.shift=ρ.map PathLaw.shift^[k+1]
    rw [Measure.map_map measurable_shift (measurable_shift.iterate _),←Function.iterate_succ']
  have pushed (k : ℕ) : ShiftAverage.shiftBy k (mass (ConditionalRank.law ρ)) = mass (ConditionalRank.law (ξ k)) := by
    induction k with
    | zero =>
      funext w
      change ρ.real _=(ρ.map PathLaw.shift^[0]).real _
      simp
    | succ k ih =>
      change ShiftAverage.shiftOp (ShiftAverage.shiftBy k (mass (ConditionalRank.law ρ)))=_
      rw [ih]
      exact funext (CyclicBridge.shift_law (move k))
  funext w
  apply Subtype.ext
  change (average PathLaw.shift measurable_shift ρ n hn : Measure PathLaw.Path).real (InvariantRank.wordAtom w) =
    ShiftAverage.averageOp n (mass (ConditionalRank.law ρ)) w
  rw [average_real _ _ _ _ _ _ (InvariantRank.measurable_wordAtom _), ShiftAverage.average_apply]
  simp_rw [pushed];rfl

/-- Theorem 3 directly for genuine one-sided probability measures, which may
change independently with each raw block length. -/
theorem nonstationary {d : ℝ} (hd : 0<d) (hd1 : d<1) {s : ℕ} (hs : 1≤s)
    (ρ : ℕ→ProbabilityMeasure PathLaw.Path)
    (ranks : ∀ n, (hankelMatrix (ConditionalRank.law (ρ n))).cRank ≤ s) :
    limsup (fun n : ℕ => mutualInfoBits d (1-d)
      (fun a : Raw n => (ρ n:Measure PathLaw.Path).real (atom a))/n) atTop ≤ rankOptimum d s ∧
      rankOptimum d s < capacity d := by
  have h := Paper.nonstationary_gap d hd hd1 s hs
  refine ⟨?_,h.1⟩
  have eq (n : ℕ) (a : Raw n) : (ρ n:Measure PathLaw.Path).real (atom a)=marginal (ConditionalRank.law (ρ n)) n a :=
    ConditionalRank.matches_law (ρ n) n a
  simpa only [eq,blockInfo] using h.2 (fun n=>ConditionalRank.law (ρ n)) (fun n=>CyclicBridge.onesided_law (ρ n)) ranks

end
end BDC.MeasureAverage
