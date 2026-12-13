import BDC.BlockModel
import BDC.PhaseEventMixing

/-! Raw p-bit blocks, their actual conditional phase word law, finite Hankel
row dimension, and exponential independence across j unobserved blocks. -/
namespace BDC.BlockProjection
open BDC.Information BDC.SpectralPhases BDC.KoopmanPhases BDC.TwoSided BDC.ExteriorAtoms
open BDC.Cylinders BDC.AlignedLaw BDC.InvariantRank BDC.ConditionalRank MeasureTheory ProbabilityTheory Set Submodule
open scoped BigOperators
noncomputable section

variable {p : ℕ}
def flatten (w : BWord p) := w.flatMap List.ofFn

@[simp] theorem flatten_append (u v : BWord p) : flatten (u++v)=flatten u++flatten v := by simp [flatten]
@[simp] theorem flatten_length (u : BWord p) : (flatten u).length=p*u.length := by
  induction u with
  | nil => simp [flatten]
  | cons b u ih =>
    change (List.ofFn b++flatten u).length=p*(u.length+1)
    rw [List.length_append,List.length_ofFn,ih,Nat.mul_succ,Nat.add_comm]

def aligned (w : BWord p) : Words p := ⟨flatten w,by simp⟩

private theorem sum_flat (p j : ℕ) (f : Word→ℝ) :
    ∑ z : Fin j→Raw p,f (flatten (List.ofFn z))=∑ x : Raw (p*j),f (List.ofFn x) := by
  induction j generalizing f with
  | zero => simp [flatten]
  | succ j ih =>
    let e := Fin.consEquiv (fun _ : Fin (j+1) => Raw p)
    rw [←e.sum_comp,Fintype.sum_prod_type,show p*(j+1)=p+p*j by rw [Nat.mul_succ,Nat.add_comm],←(Fin.appendEquiv p (p*j)).sum_comp _,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl;intro b _
    change (∑ x : Fin j→Raw p,f (flatten (List.ofFn (Fin.cons b x)))) =
      ∑ y : Raw (p*j), f (List.ofFn (Fin.append b y))
    simpa only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,flatten,List.flatMap_cons,List.ofFn_fin_append] using ih (fun w=>f (List.ofFn b++w))

variable {μ : ProbabilityMeasure Path} {s : ℕ}
/-- Ordinary word probability starting at bit index 0 conditional on phase i. -/
def phaseMass (S : Phases μ s) (i : Fin S.p) (w : BWord S.p) := (phaseMeasure S i).real (word 0 (flatten w))

theorem finite_rows_phase (pres : MeasurePreserving shift μ μ) (rk : (PathResults.matrix μ).cRank≤s)
    (S : Phases μ s) (i : Fin S.p) :
    FiniteDimensional ℝ (span ℝ (range fun u : BWord S.p => fun v : BWord S.p => phaseMass S i (u++v))) := by
  let ν := PathResults.forward μ
  let δ := phaseMeasure S i
  let : IsProbabilityMeasure δ := phase_prob S i
  let ξ := δ.map (ray 0)
  obtain ⟨E,me,_,eqE,_,_,inv⟩ := S.oneSided
  have mr := (continuous_ray 0).measurable
  have proj : MeasurePreserving (ray 0) μ ν := ⟨mr,rfl⟩
  have condEq : ξ=cond (ν:Measure PathLaw.Path) (E i) := by
    ext B mB
    change ((cond (μ:Measure Path) (S.event i)).map (ray 0)) B=_
    rw [eqE,Measure.map_apply mr mB,cond_apply ((me i).preimage mr),cond_apply (me i),
      ←proj.measure_preimage (me i).nullMeasurableSet,←proj.measure_preimage ((me i).inter mB).nullMeasurableSet]
    rfl
  have hs := (minorsVanish_iff_hankelRank_le s (PathResults.law μ)).mpr ((PathResults.matrix_eq μ) ▸ rk)
  let W := span ℝ (range (H ξ (p:=S.p)))
  have : FiniteDimensional ℝ W := by
    apply (congrArg (fun q : Measure PathLaw.Path=>FiniteDimensional ℝ (span ℝ (range (H q (p:=S.p))))) condEq).mpr
    exact finite_rows _ s hs ν (matches_law ν) (TwoSided.stationary_ray pres 0) (E i) (me i) S.p (inv i)
  let obs := (LinearMap.funLeft ℝ ℝ (aligned (p:=S.p))).comp W.subtype
  have le : span ℝ (range fun u : BWord S.p => fun v : BWord S.p => phaseMass S i (u++v))≤LinearMap.range obs := by
    apply span_le.mpr;rintro _ ⟨u,rfl⟩
    refine ⟨⟨H ξ (aligned u),subset_span ⟨_,rfl⟩⟩,?_⟩
    funext v
    change ξ.real (wordAtom (flatten u++flatten v)) = phaseMass S i (u++v)
    rw [phaseMass,flatten_append]
    exact map_measureReal_apply mr (measurable_wordAtom _)
  exact FiniteDimensional.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)

/-- Cylinder-level bound at the common phase rate for explicitly summed-out
blocks in the genuine phase law. -/
theorem phase_joint (S : Phases μ s) (i : Fin S.p) (u v : BWord S.p) (j : ℕ) :
    |(∑ z : Fin j→Raw S.p,phaseMass S i (u++List.ofFn z++v))-phaseMass S i u*phaseMass S i v| ≤
      S.K*S.ρ^j*phaseMass S i u*phaseMass S i v := by
  let δ := phaseMeasure S i
  let : IsProbabilityMeasure δ := phase_prob S i
  let ξ := δ.map (ray 0)
  let : IsProbabilityMeasure ξ := Measure.isProbabilityMeasure_map (continuous_ray 0).measurable.aemeasurable
  let t := (S.p:ℤ)*u.length
  let stop := t+(S.p*j:ℕ)
  let U := word 0 (flatten u)
  let V := word stop (flatten v)
  have past : MeasurableSet[Exterior.observed (Exterior.past t)] U := by
    have := Exterior.past_meas_word t (flatten u)
    simpa [t,flatten_length,U] using this
  have future : MeasurableSet[Exterior.observed (ray stop)] V := Exterior.future_meas_word _ _
  have relative := S.relative i (u.length:ℤ) j U V past future
  have idx : stop=(S.p*(u.length+j):ℕ) := by dsimp [stop,t];ring
  have off (n : ℕ) (x : Path) (k : ℤ) : shift^[n] x k=x (k+n) := by
    induction n generalizing k with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply'];change shift^[n] x (k+1)=_;rw [ih];congr 1;omega
  have tr : V=shift^[S.p*(u.length+j)] ⁻¹' word 0 (flatten v) := by
    change ray stop ⁻¹' _ = _ ⁻¹' (ray 0 ⁻¹' _)
    rw [←preimage_comp];congr 1;funext x k;change x (stop+k)=shift^[S.p*(u.length+j)] x (0+k)
    rw [off,idx];ring_nf
  have vt : δ.real V=phaseMass S i v := by
    have st := (S.stationary i).iterate (u.length+j)
    rw [←Function.iterate_mul] at st
    rw [tr];exact st.measureReal_preimage (measurable_word _ _).nullMeasurableSet
  have bit : (∑ z : Fin j→Raw S.p,phaseMass S i (u++List.ofFn z++v))=
      BDC.Source.joint (BDC.ConditionalRank.law ξ) (S.p*j) (flatten u) (flatten v) := by
    simp only [phaseMass,flatten_append,BDC.Source.joint,BDC.ConditionalRank.law,Cylinders.mass,ξ,
      map_measureReal_apply (continuous_ray 0).measurable (measurable_wordAtom _)]
    exact sum_flat S.p j (fun w=>δ.real (word 0 ((flatten u++w)++flatten v)))
  have mat (n : ℕ) (a : Raw n) : δ.real (atom 0 a)=BDC.Source.marginal (BDC.ConditionalRank.law ξ) n a := by
    rw [←word_ofFn];exact (map_measureReal_apply (continuous_ray 0).measurable (measurable_wordAtom _)).symm
  have join := pair_local δ (BDC.ConditionalRank.law ξ) 0 mat (S.p*j) (flatten u) (flatten v)
  have loc : (0:ℤ)+(flatten u).length+(S.p*j:ℕ)=stop := by simp [stop,t]
  rw [loc] at join
  change δ.real (U∩V)=_ at join
  rw [bit,←join]
  change |δ.real (U∩V)-δ.real U*phaseMass S i v|≤S.K*S.ρ^j*δ.real U*phaseMass S i v
  rw [←vt]
  exact relative

end
end BDC.BlockProjection
