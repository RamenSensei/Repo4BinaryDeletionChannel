import BDC.ExponentialEvents
import BDC.PathResults
import BDC.CyclicBridge

/-! TIT VII.B on the original integer-indexed path space. The phase events
are pulled back from the finite future-tail partition. -/
namespace BDC.SpectralPhases
open BDC.Cylinders BDC.PathLaw BDC.ConditionalRank BDC.TailPartition BDC.PhaseCycle
open BDC.CyclicBridge BDC.InvariantRank BDC.AlignedLaw BDC.PhaseRelative
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section

/-- Ordered measurable phases of the original path law with their genuine
conditional probabilities and their full past/future event bounds. -/
structure Phases (μ : ProbabilityMeasure TwoSided.Path) (s : ℕ) where
  p : ℕ
  positive : 0<p
  rank_bound : p≤s
  event : Fin p → Set TwoSided.Path
  measurable (i) : MeasurableSet (event i)
  disjoint : Pairwise fun i j => Disjoint (event i) (event j)
  covers : ∀ᵐ x ∂(μ : Measure TwoSided.Path), ∃ i, x∈event i
  weight (i) : (μ:Measure TwoSided.Path).real (event i) = (p:ℝ)⁻¹
  rotation (i : Fin p) : event i =ᵐ[(μ:Measure TwoSided.Path)] TwoSided.shift ⁻¹' event ⟨(i.val+1)%p,Nat.mod_lt _ positive⟩
  stationary (i) : MeasurePreserving TwoSided.shift^[p] (cond (μ:Measure TwoSided.Path) (event i)) (cond (μ:Measure TwoSided.Path) (event i))
  average (B : Set TwoSided.Path) (hB : MeasurableSet B) :
    (μ:Measure TwoSided.Path).real B = (∑ i, (cond (μ:Measure TwoSided.Path) (event i)).real B)/p
  K : ℝ
  ρ : ℝ
  prefactor : 0<K
  decay : 0<ρ ∧ ρ<1
  relative (i : Fin p) (z : ℤ) (j : ℕ) (A B : Set TwoSided.Path) :
    MeasurableSet[Exterior.observed (Exterior.past ((p:ℤ)*z))] A →
    MeasurableSet[Exterior.observed (TwoSided.ray ((p:ℤ)*z+(p*j:ℕ)))] B →
    let ν := cond (μ:Measure TwoSided.Path) (event i)
    |ν.real (A∩B)-ν.real A*ν.real B| ≤ K*ρ^j*ν.real A*ν.real B
  oneSided : ∃ E : Fin p → Set Path, (∀ i, MeasurableSet (E i)) ∧
    Pairwise (fun i j => Disjoint (E i) (E j)) ∧ (∀ i,event i=TwoSided.ray 0 ⁻¹' E i) ∧
    (∀ i,(PathResults.forward μ:Measure Path).real (E i)≠0) ∧
    (∀ i,E i =ᵐ[(PathResults.forward μ:Measure Path)] shift ⁻¹' E ⟨(i.val+1)%p,Nat.mod_lt _ positive⟩) ∧
    ∀ i,shift^[p] ⁻¹' E i =ᵐ[(PathResults.forward μ:Measure Path)] E i

private theorem total {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : I→Set Ω) (hmeas : ∀ i, MeasurableSet (E i)) (dis : Pairwise (fun i j => Disjoint (E i) (E j)))
    (cov : ∀ᵐ x ∂μ, ∃ i, x∈E i) (B : Set Ω) (hB : MeasurableSet B) : μ.real B=∑ i,μ.real (E i∩B) := by
  classical
  have eq : B =ᵐ[μ] (⋃ i, E i ∩ B : Set Ω) := by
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

/-- Every stationary ergodic two-sided binary law of real Hankel rank at most
`s` has at most `s` ordered equal-weight phases and a uniform exponential
relative mixing bound for all measurable events across every block gap. -/
theorem exists_phases (μ : ProbabilityMeasure TwoSided.Path) (erg : Ergodic TwoSided.shift μ)
    (s : ℕ) (rank : (PathResults.matrix μ).cRank ≤ s) : Nonempty (Phases μ s) := by
  classical
  let P := PathResults.law μ
  let ν := PathResults.forward μ
  have mr := (TwoSided.continuous_ray 0).measurable
  have proj : MeasurePreserving (TwoSided.ray 0) μ ν := ⟨mr,rfl⟩
  have commute : Function.Semiconj (TwoSided.ray 0) TwoSided.shift PathLaw.shift := by
    intro x;funext n;change x ((0+n)+1)=x (0+↑(n+1:ℕ));simp
  have er := proj.ergodic_of_ergodic_semiconj erg PathLaw.measurable_shift commute
  have pres := er.toMeasurePreserving
  have hp := PathResults.stationary μ erg.toMeasurePreserving
  have hm : ∀ n,Matches P n ν := matches_law ν
  have hs : MinorsVanish s P := (minorsVanish_iff_hankelRank_le s P).mpr (PathResults.matrix_eq μ ▸ rank)
  obtain ⟨F,rankBound,atoms⟩ := exists_tail_atoms P s hs ν hm
  obtain ⟨π,hπ⟩ := exists_phase_permutation pres atoms
  have non : Nonempty F := by
    by_contra! h
    have := ae_covered atoms
    exact (NeZero.ne (ν:Measure Path)) (by simpa using this)
  let a := Classical.choice non
  let h := Fintype.card F
  have hpos : 0 < h := Fintype.card_pos
  have cycle : π.IsCycleOn (Finset.univ : Finset F) := by
    refine ⟨?_,fun x _ y _ => single_cycle er atoms π hπ x y⟩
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
  let (t : Fin h) : IsProbabilityMeasure (cond ν (E t)) := cond_isProbabilityMeasure (atoms.piece _ (index t).2).positive
  
  have mass_eq (t : Fin h) : (ν:Measure Path).real (E t) = (ν:Measure Path).real a.val := by
    have eq := iterate_phase pres π hπ t.val a
    calc
      _ = (ν:Measure Path).real (shift^[t.val] ⁻¹' E t) := ((pres.iterate _).measureReal_preimage (mE t).nullMeasurableSet).symm
      _ = _ := congrArg ENNReal.toReal (measure_congr eq.symm)
  have covers : ∀ᵐ x ∂(ν:Measure Path), ∃ i : Fin h, x ∈ E i := (ae_covered atoms).mono fun _ ⟨j,hj⟩ => by
    obtain ⟨i,rfl⟩ := bij.2 j; exact ⟨i,hj⟩
  have parts := partition_sum ν E mE (fun i j hij =>
    atoms.disjoint (index i).2 (index j).2 (Subtype.val_injective.ne (bij.1.ne hij))) covers
  have sum1 := parts univ MeasurableSet.univ
  simp only [probReal_univ,inter_univ,mass_eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum1
  have hv : ((ν:Measure Path).real a.val)⁻¹ = (h : ℝ) := inv_eq_of_mul_eq_one_left sum1.symm
  have per (t : Fin h) : shift^[h] ⁻¹' E t =ᵐ[(ν:Measure Path)] E t := by
    have fixed : (π^h) (index t) = index t := by simpa [h] using cycle.pow_card_apply (Finset.mem_univ (index t))
    simpa only [fixed] using (iterate_phase pres π hπ h (index t)).symm
  let D (t : Fin h) := TwoSided.ray 0 ⁻¹' E t
  have md (t) : MeasurableSet (D t) := mr (mE t)
  have dis : Pairwise fun i j => Disjoint (D i) (D j) := by
    intro i j ij
    apply Set.disjoint_left.mpr
    intro x xi xj
    exact Set.disjoint_left.mp (atoms.disjoint (index i).2 (index j).2 (Subtype.val_injective.ne (bij.1.ne ij))) xi xj
  have cov : ∀ᵐ x ∂(μ:Measure TwoSided.Path), ∃ i,x∈D i := proj.quasiMeasurePreserving.tendsto_ae.eventually covers
  have atMass (i) : (μ:Measure TwoSided.Path).real (D i)=(h:ℝ)⁻¹ := by
    change (μ:Measure TwoSided.Path).real (TwoSided.ray 0 ⁻¹' E i)=_
    rw [proj.measureReal_preimage (mE i).nullMeasurableSet,mass_eq,←hv,inv_inv]
  have move (t : Fin h) : D t =ᵐ[(μ:Measure TwoSided.Path)] TwoSided.shift ⁻¹' D ⟨(t.val+1)%h,Nat.mod_lt _ hpos⟩ := by
    have e : E t =ᵐ[(ν:Measure Path)] shift ⁻¹' E ⟨(t.val+1)%h,Nat.mod_lt _ hpos⟩ := by simpa only [E,next] using hπ (index t)
    exact (proj.quasiMeasurePreserving.preimage_ae_eq e).trans (by rw [←Set.preimage_comp,←commute.comp_eq,Set.preimage_comp];rfl)
  have periodic (i : Fin h) : TwoSided.shift^[h] ⁻¹' D i =ᵐ[(μ:Measure TwoSided.Path)] D i := by
    have lift := proj.quasiMeasurePreserving.preimage_ae_eq (per i)
    rw [←Set.preimage_comp,←(commute.iterate_right h).comp_eq,Set.preimage_comp] at lift
    exact lift
  let δ (i : Fin h) := cond (μ:Measure TwoSided.Path) (D i)
  let (i : Fin h) : IsProbabilityMeasure (δ i) := cond_isProbabilityMeasure (by
    intro zero;have eq := atMass i;rw [measureReal_def,zero,ENNReal.toReal_zero] at eq;exact (inv_pos.mpr (Nat.cast_pos.mpr hpos)).ne' eq.symm)
  have period (i : Fin h) : MeasurePreserving TwoSided.shift^[h] (δ i) (δ i) := by
    have b := (erg.toMeasurePreserving.iterate h).restrict_preimage (md i)
    rw [Measure.restrict_congr_set (periodic i)] at b
    exact b.smul_measure _
  have rayLaw (i : Fin h) : (δ i).map (TwoSided.ray 0) = cond (ν:Measure Path) (E i) := by
    ext B mB
    rw [Measure.map_apply mr mB,show δ i=cond (μ:Measure TwoSided.Path) (D i) from rfl,cond_apply (md i),cond_apply (mE i),
      ←proj.measure_preimage (mE i).nullMeasurableSet,←proj.measure_preimage ((mE i).inter mB).nullMeasurableSet]
    rfl
  have ave (B : Set TwoSided.Path) (mB : MeasurableSet B) :
      (μ:Measure TwoSided.Path).real B=(∑ i,(δ i).real B)/h := by
    have part := total (μ:Measure TwoSided.Path) D md dis cov B mB
    have v (i) : (δ i).real B=(h:ℝ)*(μ:Measure TwoSided.Path).real (D i∩B) := by
      change (ProbabilityTheory.cond (μ:Measure TwoSided.Path) (D i)).real B=_
      have c : (cond (μ:Measure TwoSided.Path) (D i)).real B=((μ:Measure TwoSided.Path).real (D i))⁻¹*(μ:Measure TwoSided.Path).real (D i∩B) := by
        rw [Measure.real,cond_apply (md i),ENNReal.toReal_mul,ENNReal.toReal_inv];rfl
      rwa [atMass,inv_inv] at c
    simp only [v,←Finset.mul_sum,←part];field_simp
  choose k q kpos qpos qlt small using fun i : Fin h => PhaseExponential.phase hp s hs (ν:Measure Path) hm atoms (index i) h hpos (per i)
  let K := ∑ i,k i
  let ρ := Finset.univ.sup' Finset.univ_nonempty q
  have Kge (i) : k i ≤ K := Finset.single_le_sum (fun j _ => (kpos j).le) (Finset.mem_univ _)
  have qge (i) : q i ≤ ρ := Finset.le_sup' q (Finset.mem_univ i)
  let i0 : Fin h := ⟨0,hpos⟩
  refine ⟨⟨h,hpos,by simpa [h] using rankBound,D,md,dis,cov,atMass,move,period,ave,K,ρ,(kpos i0).trans_le (Kge _),
    ⟨(qpos i0).trans_le (qge _),(Finset.sup'_lt_iff Finset.univ_nonempty).mpr (fun i _ => qlt i)⟩,?_,⟨E,mE,fun i j hij => atoms.disjoint (index i).2 (index j).2 (Subtype.val_injective.ne (bij.1.ne hij)),fun _ => rfl,fun i => ENNReal.toReal_ne_zero.mpr ⟨(atoms.piece _ (index i).2).positive,measure_ne_top _ _⟩,fun i => by simpa only [E,next] using hπ (index i),per⟩⟩⟩
  intro i
  apply ExponentialEvents.full hpos (period i)
  intro j u v
  dsimp only
  rw [rayLaw]
  apply (small i j u v).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (Kge i) (pow_le_pow_left₀ (qpos i).le (qge i) j) (pow_nonneg (qpos i).le _) ((kpos i).le.trans (Kge i))) measureReal_nonneg) measureReal_nonneg

end
end BDC.SpectralPhases
