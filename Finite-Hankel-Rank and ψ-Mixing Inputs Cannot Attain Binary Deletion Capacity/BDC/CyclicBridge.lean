import BDC.PhaseRelative
import BDC.Claims

/-! Exact bridge from a finite-rank ergodic path law to the paper gate's uniform,
cyclically indexed array of one-sided bit laws. -/
namespace BDC.CyclicBridge
open BDC.PathLaw BDC.PathJoint BDC.Cylinders BDC.Source BDC.InvariantRank BDC.ConditionalRank
open BDC.TailPartition BDC.PhaseCycle BDC.PhaseRelative BDC.ShiftAverage BDC.Claims
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators
noncomputable section

theorem onesided_law (ν : Measure Path) [IsProbabilityMeasure ν] : OneSided (mass (law ν)) := by
  have em : wordAtom [] = univ := by ext x; simp [wordAtom]
  have last (w : Word) (b : Bool) : wordAtom (w ++ [b]) = atom (Fin.snoc w.get b) := by
    rw [← wordAtom_ofFn,List.ofFn_succ']
    simp only [Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append,List.ofFn_get]
  refine ⟨by change ν.real (wordAtom []) = 1; simp [em],fun _ => measureReal_nonneg,fun w => ?_⟩
  have eq : wordAtom w = atom w.get := by rw [← wordAtom_ofFn,List.ofFn_get]
  change ν.real _ = ν.real _ + ν.real _
  rw [last,last,eq,atom_snoc_split,measureReal_union (atom_snoc_disjoint _) (clopen_atom _).isOpen.measurableSet]

theorem shift_law {ν ξ : Measure Path} [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (move : MeasurePreserving shift ν ξ) (w : Word) : shiftOp (mass (law ν)) w = mass (law ξ) w := by
  have bit (b : Bool) : wordAtom [b] = {x : Path | x 0 = b} := by
    ext x; change (∀ i (hi : i < [b].length), x i = [b][i]) ↔ _
    constructor
    · intro h; exact h 0 (by simp)
    · intro h i hi; have : i = 0 := by simpa using hi
      subst i; exact h
  have first (b : Bool) : wordAtom (b :: w) = {x : Path | x 0 = b} ∩ shift ⁻¹' wordAtom w := by
    simpa [bit] using word_append [b] w
  have split : shift ⁻¹' wordAtom w = wordAtom (false :: w) ∪ wordAtom (true :: w) := by
    ext x; simp only [first,mem_union,mem_inter_iff,mem_ofPred_eq]; cases x 0 <;> simp
  have apart : Disjoint (wordAtom (false :: w)) (wordAtom (true :: w)) := by
    rw [Set.disjoint_left]
    intro x h k; rw [first] at h k
    exact Bool.false_ne_true (h.1.symm.trans k.1)
  change ν.real _ + ν.real _ = ξ.real _
  rw [← move.measureReal_preimage (measurable_wordAtom _).nullMeasurableSet,split,measureReal_union apart
    (measurable_wordAtom _)]

theorem partition_sum {ι : Type} [Fintype ι] (μ : Measure Path) [IsFiniteMeasure μ]
    (E : ι → Set Path) (hmeas : ∀ i, MeasurableSet (E i)) (dis : Pairwise (fun i j => Disjoint (E i) (E j)))
    (cov : ∀ᵐ x ∂μ, ∃ i, x ∈ E i) (B : Set Path) (hB : MeasurableSet B) :
    μ.real B = ∑ i, μ.real (E i ∩ B) := by
  classical
  have eq : B =ᵐ[μ] (⋃ i, E i ∩ B : Set Path) := by
    filter_upwards [cov] with x h
    apply propext
    change x ∈ B ↔ x ∈ ⋃ i, E i ∩ B
    simp [Set.mem_iUnion,exists_and_right,h]
  rw [Measure.real,measure_congr eq]
  change μ.real (⋃ i, E i ∩ B) = _
  simpa only [Finset.mem_univ,Set.iUnion_true] using
    (measureReal_biUnion_finset (μ := μ) (s := Finset.univ) (f := fun i => E i ∩ B)
      (fun a _ b _ hab => (dis hab).mono inter_subset_left inter_subset_left)
      (fun i _ => (hmeas i).inter hB))

theorem aligned_of_psi (ν : Measure Path) [IsProbabilityMeasure ν] (p : ℕ) (hp : 0 < p) (h : Psi ν p) :
    ∃ g c C, 0 < c ∧ c ≤ C ∧ AlignedBounds (law ν) p g c C := by
  obtain ⟨g,hg⟩ := h (1/2) (by norm_num)
  refine ⟨p*g,1/2,3/2,by norm_num,by norm_num,?_⟩
  rintro _ hj ⟨k,rfl⟩ u v hu hv
  have hk : g ≤ k := Nat.le_of_mul_le_mul_left hj hp
  have z := hg k hk ⟨u,hu⟩ ⟨v,hv⟩
  change |joint (law ν) (p*k) u v - mass (law ν) u * mass (law ν) v| ≤
    1/2 * mass (law ν) u * mass (law ν) v at z
  obtain ⟨a,b⟩ := abs_le.mp z
  constructor <;> linarith

theorem ergodic_cyclic (P : Family) (_hp : Stationary P) (s : ℕ) (hs : MinorsVanish s P)
    (μ : Measure Path) [IsProbabilityMeasure μ] (hm : ∀ n, Matches P n μ)
    (erg : Ergodic shift μ) : CyclicComparison P := by
  classical
  let pres := erg.toMeasurePreserving
  obtain ⟨F,_,atoms⟩ := exists_tail_atoms P s hs μ hm
  obtain ⟨π,hπ⟩ := exists_phase_permutation pres atoms
  have non : Nonempty F := by
    by_contra! h
    have := ae_covered atoms
    exact (NeZero.ne μ) (by simpa using this)
  let a := Classical.choice non
  let h := Fintype.card F
  have hpos : 0 < h := Fintype.card_pos
  have cycle : π.IsCycleOn (Finset.univ : Finset F) := by
    refine ⟨?_,fun x _ y _ => single_cycle erg atoms π hπ x y⟩
    rw [Finset.coe_univ]; exact π.bijective.bijOn_univ
  let index (t : Fin h) := (π ^ t.val) a
  have bij : Function.Bijective index := by
    refine ⟨?_,fun b => ?_⟩
    · intro i j eq
      have m := (cycle.pow_apply_eq_pow_apply (Finset.mem_univ a)).mp eq
      apply Fin.ext
      change (i.val % (Finset.univ : Finset F).card = j.val % (Finset.univ : Finset F).card) at m
      rw [Finset.card_univ] at m
      change i.val % h = j.val % h at m
      simpa only [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using m
    · obtain ⟨n,hn,e⟩ := cycle.exists_pow_eq (Finset.mem_univ a) (Finset.mem_univ b)
      exact ⟨⟨n,by simpa [h] using hn⟩,e⟩
  have next (t : Fin h) : index ⟨(t.val+1)%h,Nat.mod_lt _ hpos⟩ = π (index t) := by
    change (π^((t.val+1)%h)) a = π ((π^t.val) a)
    rw [← Equiv.Perm.mul_apply,← pow_succ']
    apply (cycle.pow_apply_eq_pow_apply (Finset.mem_univ a)).mpr
    simp [h,Nat.ModEq]
  let E (t : Fin h) := (index t).val
  have mE (t : Fin h) := TailRank.tail_measurable (atoms.piece _ (index t).2).tail
  have pm (t : Fin h) (B : Set Path) (mb : MeasurableSet B) :
      (cond μ (E t)).real B = (μ.real (E t))⁻¹ * μ.real (E t ∩ B) := by
    rw [Measure.real,cond_apply (show MeasurableSet (E t) from mE t),ENNReal.toReal_mul,ENNReal.toReal_inv]
    rfl
  let (t : Fin h) : IsProbabilityMeasure (cond μ (E t)) := cond_isProbabilityMeasure (atoms.piece _ (index t).2).positive
  let phases (t : Fin h) := law (cond μ (E t))
  have mass_eq (t : Fin h) : μ.real (E t) = μ.real a.val := by
    have eq := iterate_phase pres π hπ t.val a
    calc
      _ = μ.real (shift^[t.val] ⁻¹' E t) := ((pres.iterate _).measureReal_preimage (mE t).nullMeasurableSet).symm
      _ = _ := congrArg ENNReal.toReal (measure_congr eq.symm)
  have covers : ∀ᵐ x ∂μ, ∃ i : Fin h, x ∈ E i := (ae_covered atoms).mono fun _ ⟨j,hj⟩ => by
    obtain ⟨i,rfl⟩ := bij.2 j; exact ⟨i,hj⟩
  have total := partition_sum μ E mE (fun i j hij =>
    atoms.disjoint (index i).2 (index j).2 (Subtype.val_injective.ne (bij.1.ne hij))) covers
  have sum1 := total univ MeasurableSet.univ
  simp only [probReal_univ,inter_univ,mass_eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum1
  have hv : (μ.real a.val)⁻¹ = (h : ℝ) := inv_eq_of_mul_eq_one_left sum1.symm
  have per (t : Fin h) : shift^[h] ⁻¹' E t =ᵐ[μ] E t := by
    have fixed : (π^h) (index t) = index t := by simpa [h] using cycle.pow_card_apply (Finset.mem_univ (index t))
    simpa only [fixed] using (iterate_phase pres π hπ h (index t)).symm
  refine ⟨h,hpos,phases,fun t => onesided_law _,fun t w => ?_,fun w => ?_,fun t => ?_⟩
  · let t' : Fin h := ⟨(t.val+1)%h,Nat.mod_lt _ hpos⟩
    have eq : E t =ᵐ[μ] shift ⁻¹' E t' := by simpa only [E,t',next] using hπ (index t)
    have mp := pres.restrict_preimage (mE t')
    rw [Measure.restrict_congr_set eq.symm] at mp
    have me : μ (E t) = μ (E t') := (measure_congr eq).trans (pres.measure_preimage (mE t').nullMeasurableSet)
    apply shift_law (ν := cond μ (E t)) (ξ := cond μ (E t'))
    unfold ProbabilityTheory.cond
    rw [me]
    exact mp.smul_measure _
  · have eq : wordAtom w = atom w.get := by rw [← wordAtom_ofFn,List.ofFn_get]
    have wP : μ.real (wordAtom w) = mass P w := by rw [eq,hm]; simp [marginal]
    have val (t : Fin h) : mass (phases t) w = (h:ℝ) * μ.real (E t ∩ wordAtom w) := by
      change (cond μ (E t)).real _ = _
      rw [pm _ _ (measurable_wordAtom w),mass_eq,hv]
    simp only [val,← Finset.mul_sum,← total _ (measurable_wordAtom _),wP]
    field_simp [show (h:ℝ) ≠ 0 by exact_mod_cast hpos.ne']
  · exact aligned_of_psi _ h hpos (phase_psi P s hs μ hm pres atoms (index t) h hpos (per t))

end
end BDC.CyclicBridge
