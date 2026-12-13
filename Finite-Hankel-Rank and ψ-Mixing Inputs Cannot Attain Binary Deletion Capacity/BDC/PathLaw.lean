import BDC.Source
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The one-sided path measure associated with a stationary binary cylinder law. -/
namespace BDC.PathLaw
open BDC.Cylinders BDC.Source MeasureTheory Set Topology Filter
open scoped BigOperators ENNReal
noncomputable section

abbrev Path := ℕ → Bool
def initial (n : ℕ) (x : Path) : Fin n → Bool := fun i => x i.val
def atom {n : ℕ} (a : Fin n → Bool) : Set Path := initial n ⁻¹' {a}
def shift (x : Path) : Path := fun k => x (k+1)

theorem clopen_atom {n : ℕ} (a : Fin n → Bool) : IsClopen (atom a) :=
  (isClopen_discrete {a}).preimage (continuous_pi fun i => continuous_apply i.val)

theorem measurable_shift : Measurable shift := measurable_pi_lambda _ fun i => measurable_pi_apply (i+1)

def complete {n : ℕ} (a : Fin n → Bool) : Path := fun k => if h : k < n then a ⟨k,h⟩ else false

@[simp] theorem initial_complete {n : ℕ} (a : Fin n → Bool) : initial n (complete a) = a := by
  funext i
  simp [initial,complete,i.isLt]

def finiteApprox (P : Family) (n : ℕ) : Measure Path :=
  Measure.sum fun a : Fin n → Bool => ENNReal.ofReal (marginal P n a) • Measure.dirac (complete a)

private theorem prob_finiteApprox (P : Family) (hp : Stationary P) (n : ℕ) :
    IsProbabilityMeasure (finiteApprox P n) := by
  constructor
  rw [finiteApprox, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => marginal_nonneg P n a), marginal_total P hp, ENNReal.ofReal_one]

theorem finiteApprox_atom (P : Family) {n : ℕ} (a : Fin n → Bool) :
    (finiteApprox P n).real (atom a) = marginal P n a := by
  classical
  rw [Measure.real, finiteApprox, Measure.sum_apply _ (clopen_atom a).isOpen.measurableSet, tsum_fintype]
  simp [Measure.smul_apply,
    Set.indicator_apply, atom, ENNReal.toReal_ofReal (marginal_nonneg P n a)]

private theorem snoc_mem_iff {n : ℕ} (x : Path) (a : Fin n → Bool) (b : Bool) :
    x ∈ atom (Fin.snoc a b) ↔ x ∈ atom a ∧ x n = b := by
  change initial (n+1) x = Fin.snoc a b ↔ initial n x = a ∧ x n = b
  constructor
  · intro h
    exact ⟨funext (fun i => by simpa [initial] using congrFun h i.castSucc),
      by simpa [initial] using congrFun h (Fin.last n)⟩
  · rintro ⟨h,hb⟩
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [initial] using hb
    · simpa [initial] using congrFun h i

theorem atom_snoc_split {n : ℕ} (a : Fin n → Bool) :
    atom a = atom (Fin.snoc a false) ∪ atom (Fin.snoc a true) := by
  ext x
  simp only [mem_union, snoc_mem_iff]
  cases x n <;> simp

theorem atom_snoc_disjoint {n : ℕ} (a : Fin n → Bool) :
    Disjoint (atom (Fin.snoc a false)) (atom (Fin.snoc a true)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact Bool.false_ne_true ((snoc_mem_iff _ _ _ |>.mp hx).2.symm.trans (snoc_mem_iff _ _ _ |>.mp hy).2)

private theorem list_snoc {n : ℕ} (a : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc a b) = List.ofFn a ++ [b] := by
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append]

def Matches (P : Family) (n : ℕ) (μ : Measure Path) : Prop :=
  ∀ a : Fin n → Bool, μ.real (atom a) = marginal P n a

theorem exists_path_law (P : Family) (hp : Stationary P) :
    ∃ μ : ProbabilityMeasure Path, ∀ n, Matches P n μ := by
  let K (n : ℕ) := {μ : ProbabilityMeasure Path | Matches P n μ}
  have closed (n : ℕ) : IsClosed (K n) := by
    change IsClosed {μ : ProbabilityMeasure Path | ∀ a : Fin n → Bool, (μ : Measure Path).real (atom a) = _}
    simp only [ofPred_forall]
    refine isClosed_iInter fun a => isClosed_eq ?_ continuous_const
    simp only [ProbabilityMeasure.measureReal_eq_coe_coeFn]
    apply NNReal.continuous_coe.comp
    exact continuous_iff_continuousAt.mpr fun μ =>
      ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id (clopen_atom a)
  have desc (n : ℕ) : K (n+1) ⊆ K n := by
    intro μ h a
    rw [atom_snoc_split, measureReal_union (atom_snoc_disjoint a) (clopen_atom _).isOpen.measurableSet,
      h (Fin.snoc a false), h (Fin.snoc a true)]
    simpa only [marginal, list_snoc] using (hp.2.2 (List.ofFn a)).symm
  have inhabited (n : ℕ) : (K n).Nonempty :=
    ⟨⟨finiteApprox P n, prob_finiteApprox P hp n⟩, finiteApprox_atom P⟩
  obtain ⟨μ,hμ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K desc inhabited
    (closed 0).isCompact closed
  exact ⟨μ, mem_iInter.mp hμ⟩

theorem measurable_initial (n : ℕ) : Measurable (initial n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val

/-- Every measurable cylinder on countably many coordinates looks only at a finite initial segment. -/
theorem finite_event {C : Set Path} (hC : C ∈ measurableCylinders (fun _ : ℕ => Bool)) :
    ∃ (n : ℕ) (S : Set (Fin n → Bool)), C = initial n ⁻¹' S := by
  rw [measurableCylinders_nat] at hC
  simp only [Set.mem_iUnion,Set.mem_singleton_iff] at hC
  obtain ⟨k,S,_,rfl⟩ := hC
  exact ⟨k+1, (fun a (i : ↥(Finset.Iic k)) => a ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩) ⁻¹' S, rfl⟩

/-- Finite initial-word probabilities determine the whole path law. -/
theorem ext_path {μ ν : Measure Path} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n (a : Fin n → Bool), μ.real (atom a) = ν.real (atom a)) : μ = ν := by
  have maps (n : ℕ) : μ.map (initial n) = ν.map (initial n) := by
    apply Measure.ext_of_singleton
    intro a
    rw [Measure.map_apply (measurable_initial n) (measurableSet_singleton a),
      Measure.map_apply (measurable_initial n) (measurableSet_singleton a)]
    change μ (atom a) = ν (atom a)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp (h n a)
  apply ext_of_generate_finite (measurableCylinders fun _ : ℕ => Bool)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders _ (by simp)
  intro C hC
  obtain ⟨n,S,rfl⟩ := finite_event hC
  have hS : MeasurableSet S := Set.Finite.measurableSet (Set.toFinite S)
  rw [← Measure.map_apply (measurable_initial n) hS, maps, Measure.map_apply (measurable_initial n) hS]

private theorem cons_mem_iff {n : ℕ} (x : Path) (b : Bool) (a : Fin n → Bool) :
    x ∈ atom (Fin.cons b a) ↔ x 0 = b ∧ shift x ∈ atom a := by
  change initial (n+1) x = Fin.cons b a ↔ x 0 = b ∧ initial n (shift x) = a
  constructor
  · intro h
    exact ⟨by simpa [initial] using congrFun h 0,
      funext (fun i => by simpa [initial,shift] using congrFun h i.succ)⟩
  · rintro ⟨hb,h⟩
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [initial] using hb
    · simpa [initial,shift] using congrFun h i

theorem measurePreserving_shift (P : Family) (hp : Stationary P) (μ : Measure Path)
    [IsProbabilityMeasure μ] (hm : ∀ n, Matches P n μ) : MeasurePreserving shift μ μ := by
  refine ⟨measurable_shift, ?_⟩
  let : IsProbabilityMeasure (μ.map shift) := Measure.isProbabilityMeasure_map measurable_shift.aemeasurable
  apply ext_path
  intro n a
  have split : shift ⁻¹' atom a = atom (Fin.cons false a) ∪ atom (Fin.cons true a) := by
    ext x
    simp only [Set.mem_union,Set.mem_preimage,cons_mem_iff]
    cases x 0 <;> simp
  have disj : Disjoint (atom (Fin.cons false a)) (atom (Fin.cons true a)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact Bool.false_ne_true ((cons_mem_iff _ _ _ |>.mp hx).1.symm.trans (cons_mem_iff _ _ _ |>.mp hy).1)
  rw [map_measureReal_apply measurable_shift (clopen_atom a).isOpen.measurableSet,split,
    measureReal_union disj (clopen_atom _).isOpen.measurableSet,hm,hm,hm]
  simpa [marginal] using (hp.2.1 (List.ofFn a)).symm

/-- Every measurable event is approximable in probability by initial-word events. -/
theorem approximate_event (μ : Measure Path) [IsFiniteMeasure μ] {E : Set Path}
    (hE : MeasurableSet E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (S : Set (Fin n → Bool)), μ.real (symmDiff E (initial n ⁻¹' S)) < ε := by
  have algebra : IsSetAlgebra (measurableCylinders fun _ : ℕ => Bool) :=
    ⟨empty_mem_measurableCylinders _, fun {_} h => compl_mem_measurableCylinders h,
      fun {_ _} h k => union_mem_measurableCylinders h k⟩
  obtain ⟨C,hC,h⟩ := (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ algebra
    generateFrom_measurableCylinders.symm).approx E hE (measure_ne_top μ E) ε hε
  obtain ⟨n,S,rfl⟩ := finite_event hC
  exact ⟨n,S, by simpa [Measure.real, ENNReal.toReal_ofReal hε.le] using
    ((ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr h)⟩

end
end BDC.PathLaw
