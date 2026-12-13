import BDC.VisibleMarkov
import BDC.BradleyBinary
import BDC.PhaseExponential

/-! Exponential relative mixing of the visible positive finite-order
approximants: prediction rows are scalar multiples of their finite-context
rows. The same constants control every raw word and every separating gap. -/
namespace BDC.MarkovExponential
open BDC.Cylinders BDC.Source BDC.VisibleMarkov BDC.PathLaw BDC.InvariantRank BDC.Information
open BDC.AlignedLaw BDC.PhaseRelative MeasureTheory Set Submodule
noncomputable section

/-- The geometric comparison is valid for any law satisfying the positive
visible Markov predicate, in particular for the approximating sequence. -/
theorem words {R : Family} {k : ℕ} (h : PrimitiveMarkov k R) : ∃ K ρ : ℝ,
    0<K ∧ 0<ρ ∧ ρ<1 ∧ ∀ j (u v : Word),
      |joint R j u v - mass R u*mass R v| ≤ K*ρ^j*mass R u*mass R v := by
  obtain ⟨ν,hm⟩ := exists_path_law R h.1
  have pres := measurePreserving_shift R h.1 ν hm
  obtain ⟨μ,rays,ps⟩ := BDC.TwoSided.extend ν pres
  have mat (s : ℤ) (n : ℕ) (a : Raw n) : (μ:Measure BDC.TwoSided.Path).real (BDC.TwoSided.atom s a)=marginal R n a := by
    rw [BDC.TwoSided.atom,←map_measureReal_apply (BDC.TwoSided.continuous_ray s).measurable (clopen_atom a).isOpen.measurableSet,rays,hm]
  obtain ⟨c,C,cp,_,bd⟩ := comparison h.1 h.2.1 k
  rw [h.reconstruct] at bd
  have ord : c≤C := by simpa [h.1.1] using (bd 0 le_rfl [] []).1.trans (bd 0 le_rfl [] []).2
  have psi := (BDC.Exterior.psi_iff μ R mat).mpr (BDC.BradleyBinary.one_gap μ ps 0 cp ord ((BDC.Exterior.product_iff μ R mat 0 c C).mp bd))
  have w (u : Word) : (ν:Measure Path).real (wordAtom u) = mass R u := by
    simpa only [←wordAtom_ofFn,List.ofFn_get,marginal] using hm u.length u.get
  have sew (j : ℕ) (u v : Words 1) : separated (ν:Measure Path) j u v=joint R j u.val v.val := by
    change joint (BDC.ConditionalRank.law (ν:Measure Path)) (1*j) u.val v.val=joint R j u.val v.val
    have e : BDC.ConditionalRank.law (ν:Measure Path)=R := by funext t;apply Subtype.ext;exact w t
    rw [e,one_mul]
  have one : Psi (ν:Measure Path) 1 := by
    intro ε ep
    obtain ⟨g,b⟩ := psi ε ep
    refine ⟨g,fun j hj u v => ?_⟩
    rw [sew,weight,weight,w,w,abs_le]
    have e := b j hj u.val v.val
    constructor <;> nlinarith only [e.1,e.2]
  let W (b : BDC.Subadditivity.Out k) : Words 1 := ⟨BDC.Subadditivity.word k b,one_dvd _⟩
  let V := span ℝ (range (fun b => H (ν:Measure Path) (W b)))
  have : FiniteDimensional ℝ V := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have le : span ℝ (range (H (ν:Measure Path) (p:=1))) ≤ V := by
    apply span_le.mpr
    rintro _ ⟨u,rfl⟩
    let b := BDC.Subadditivity.encode k (suffix k u.val)
    have eq : (W b).val=suffix k u.val := BDC.Subadditivity.word_encode _ _ (by simp [suffix];omega)
    have factor (v : Word) := prediction h.1 h.2.1 k u.val v
    simp only [h.reconstruct] at factor
    have Hrow : H (ν:Measure Path) u = (mass R u.val/mass R (suffix k u.val)) • H (ν:Measure Path) (W b) := by
      funext v
      simpa only [H,weight,cat,w,eq,Pi.smul_apply,smul_eq_mul] using factor v.val
    rw [Hrow]
    exact V.smul_mem _ (subset_span ⟨b,rfl⟩)
  have fin := FiniteDimensional.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)
  have p1 : MeasurePreserving shift^[1] (ν:Measure Path) ν := by simpa using pres
  obtain ⟨K,ρ,kp,rp,ru,ge⟩ := BDC.PhaseExponential.geometric ν p1 fin one
  exact ⟨K,ρ,kp,rp,ru,fun j u v => by simpa only [sew,weight,w] using ge j ⟨u,one_dvd _⟩ ⟨v,one_dvd _⟩⟩

end
end BDC.MarkovExponential
