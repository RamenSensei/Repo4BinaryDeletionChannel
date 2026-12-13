import BDC.TwoSided
import BDC.TotalErgodic

/-! A cyclic source on actual paths, at every integer raw origin. -/
namespace BDC.CyclicPath
open BDC.Cylinders BDC.Source BDC.Information BDC.CyclicGeometry BDC.TwoSided MeasureTheory Set
open Fin.NatCast Fin.IntCast
noncomputable section

def phaseAt {P : Family} (S : System P) (i : Fin S.h) (s : ℤ) : Fin S.h :=
  letI : NeZero S.h := ⟨S.positive.ne'⟩
  i+s • (1:Fin S.h)

theorem phaseAt_add_nat {P : Family} (S : System P) (i : Fin S.h) (s : ℤ) (n : ℕ) :
    phaseAt S i (s+(n:ℤ))=S.advance (phaseAt S i s) n := by
  letI : NeZero S.h := ⟨S.positive.ne'⟩
  have next (j : Fin S.h) (k : ℕ) : S.advance j (k+1)=S.advance j k+1 := by
    apply Fin.ext
    change (j.val+(k+1))%S.h = (((j.val+k)%S.h) + (1:Fin S.h).val)%S.h
    simp only [Fin.val_one',Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
  induction n with
  | zero => simp [System.advance,Nat.mod_eq_of_lt]
  | succ n ih =>
    rw [next,←ih,show s+((↑(n+1:ℕ)):ℤ)=(s+(n:ℤ))+1 by omega]
    simp [phaseAt,add_zsmul,add_assoc]

private theorem shifted {P : Family} (S : System P) (i : Fin S.h) (μ : Measure PathLaw.Path)
    [IsProbabilityMeasure μ] (mat : ∀ n, PathLaw.Matches (S.phases i) n μ) (k n : ℕ) (a : Raw n) :
    (μ.map (PathLaw.shift^[k])).real (PathLaw.atom a) = marginal (S.phases (S.advance i k)) n a := by
  rw [map_measureReal_apply (PathLaw.measurable_shift.iterate _) (PathLaw.clopen_atom _).isOpen.measurableSet]
  have e := InvariantRank.finite_event_mass μ (Finset.univ : Finset (Raw k))
    ((PathLaw.shift^[k]) ⁻¹' PathLaw.atom a) ((PathLaw.measurable_shift.iterate _) (PathLaw.clopen_atom _).isOpen.measurableSet)
  have read (m) (y : Raw m) : μ.real (PathLaw.atom y) = mass (S.phases i) (List.ofFn y) := mat m y
  simp only [Finset.coe_univ,Set.preimage_univ,univ_inter,InvariantRank.atom_append,read,List.ofFn_fin_append] at e
  exact e.trans (CyclicMean.alias_prefix S i k (List.ofFn a))

private theorem evolving (ν : ℤ → ProbabilityMeasure PathLaw.Path)
    (step : ∀ s, ((ν s : Measure PathLaw.Path).map PathLaw.shift) = ν (s+1)) :
    ∃ μ : ProbabilityMeasure Path, ∀ s : ℤ, (μ : Measure Path).map (ray s) = ν s := by
  let K (n : ℕ) := {μ : ProbabilityMeasure Path |
    μ.map (continuous_ray (-(n:ℤ))).measurable.aemeasurable = ν (-(n:ℤ))}
  have closed (n) : IsClosed (K n) := isClosed_eq (ProbabilityMeasure.continuous_map (continuous_ray _)) continuous_const
  have move (s : ℤ) : PathLaw.shift ∘ ray s = ray (s+1) := by
    funext x k;change x (s+(↑(k+1:ℕ):ℤ))=x ((s+1)+k);congr 1;omega
  have desc (n : ℕ) : K (n+1) ⊆ K n := by
    intro μ h
    apply Subtype.ext
    have e := congrArg ProbabilityMeasure.toMeasure h
    change (μ : Measure Path).map (ray (-(↑(n+1:ℕ):ℤ))) = ν (-(↑(n+1:ℕ):ℤ)) at e
    have t := congrArg (Measure.map PathLaw.shift) e
    rw [Measure.map_map PathLaw.measurable_shift (continuous_ray _).measurable,move,step] at t
    simpa using t
  have inhabited (n : ℕ) : (K n).Nonempty := by
    let s : ℤ := -(n:ℤ)
    let f (x : PathLaw.Path) (j : ℤ) := x (j-s).toNat
    have mf : Measurable f := measurable_pi_lambda _ (fun j => measurable_pi_apply _)
    have rr : ray s ∘ f=id := by funext x k;change x (s+k-s).toNat=x k;congr 1;omega
    refine ⟨(ν s).map mf.aemeasurable,?_⟩
    apply Subtype.ext
    change (((ν s) : Measure PathLaw.Path).map f).map (ray s)=ν s
    rw [Measure.map_map (continuous_ray _).measurable mf,rr,Measure.map_id]
  obtain ⟨μ,hμ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K desc inhabited
    (closed 0).isCompact closed
  have neg (n : ℕ) : (μ : Measure Path).map (ray (-(n:ℤ))) = ν (-(n:ℤ)) :=
    congrArg ProbabilityMeasure.toMeasure (Set.mem_iInter.mp hμ n)
  refine ⟨μ,?_⟩
  intro s
  cases s with
  | ofNat n =>
    induction n with
    | zero => simpa using neg 0
    | succ n ih =>
      change (μ : Measure Path).map (ray ((n:ℤ)+1))=ν ((n:ℤ)+1)
      change (μ:Measure Path).map (ray (n:ℤ))=ν (n:ℤ) at ih
      rw [←move,←Measure.map_map PathLaw.measurable_shift (continuous_ray _).measurable,ih,step]
  | negSucc n => exact neg (n+1)

/-- The phase labels are fixed at site zero. An interval beginning at any
negative or positive site has the distribution of its own starting phase. -/
theorem exists_law {P : Family} (S : System P) (i : Fin S.h) :
    ∃ μ : ProbabilityMeasure Path, ∀ (s : ℤ) (n : ℕ) (a : Raw n),
      (μ : Measure Path).real (atom s a)=marginal (S.phases (phaseAt S i s)) n a := by
  choose η hη _ using TotalErgodic.phase_path S
  let ν (s : ℤ) := η (phaseAt S i s)
  have step (s : ℤ) : ((ν s : Measure PathLaw.Path).map PathLaw.shift)=ν (s+1) := by
    letI : IsProbabilityMeasure ((ν s : Measure PathLaw.Path).map PathLaw.shift) := Measure.isProbabilityMeasure_map PathLaw.measurable_shift.aemeasurable
    apply PathLaw.ext_path
    intro n a
    rw [hη (phaseAt S i (s+1)) n a]
    rw [show (1:ℤ)=((1:ℕ):ℤ) from rfl,phaseAt_add_nat]
    simpa using shifted S (phaseAt S i s) _ (hη _) 1 n a
  obtain ⟨μ,hm⟩ := evolving ν step
  refine ⟨μ,?_⟩;intro s n a
  rw [atom,← map_measureReal_apply (continuous_ray _).measurable (PathLaw.clopen_atom _).isOpen.measurableSet,hm,hη (phaseAt S i s) n a]

end
end BDC.CyclicPath
