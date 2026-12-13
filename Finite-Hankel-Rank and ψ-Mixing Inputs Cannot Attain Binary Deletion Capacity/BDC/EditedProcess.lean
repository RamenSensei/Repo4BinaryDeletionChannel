import BDC.StationaryEditWindows
import BDC.ManuscriptPaths

namespace BDC.EditedProcess
open BDC.TwoSided BDC.PathResults BDC.StationaryEditWindows BDC.CyclicGeometry BDC.CyclicVariation
open BDC.Cylinders (mass)
open BDC.Information BDC.Rate BDC.IndependentBlocks MeasureTheory Filter
noncomputable section

/-- On the original two-sided binary path space, the strictly better stationary
law has exactly the cylinder probabilities of the randomized independent blocks
of the specified edited input, for every sufficiently large raw length.
The caller selects any aligned buffer before the support words are chosen. -/
theorem improved_laws {d : ℝ} (hd : 0<d) (hd1 : d<1) (μ : ProbabilityMeasure Path)
    (st : MeasurePreserving shift μ μ) (S : System (law μ)) (hp : 0<rate d (law μ))
    (i : Fin S.h) (L : ℕ) (aligned : S.h ∣ L) (large : S.G ≤ L)
    {ε : ℝ} (he : 0<ε) (he1 : ε<1) :
    ∃ (J V : Channel.Word) (θ : ℝ), J.length=V.length ∧ S.h ∣ J.length ∧ J≠V ∧
      0<mass (S.phases i) J ∧ 0<mass (S.phases i) V ∧ 0<θ ∧ θ<1 ∧
      θ=ε*min 1 (mass (S.phases i) V/mass (S.phases i) J) ∧
      ∀ᶠ n : ℕ in atTop, let w := J.length+2*L; let k := coveringCells n w
        ∃ (grid : InputLaw (k*w)) (hn : 0<n) (split : n+(k*w-n)=k*w),
          grid.val=editedWeights (S.phases i) k L J V θ ∧ k*w-n<w ∧
          let p := takePrefix split grid
          n*rate d (law μ)+cost d (1-d) n < mutualInfoBits d (1-d) p.val ∧
          ∃ ν : ProbabilityMeasure Path, MeasurePreserving shift ν ν ∧
            law ν=Corrections.blockStationary p hn ∧ rate d (law μ)<rate d (law ν) := by
  obtain ⟨J,V,θ,len,divJ,ne,jp,vp,ht,ht1,formula,windows⟩ :=
    aligned_windows hd hd1 S (stationary μ st) hp i L aligned large he he1
  refine ⟨J,V,θ,len,divJ,ne,jp,vp,ht,ht1,formula,?_⟩
  filter_upwards [windows] with n window
  obtain ⟨grid,hn,split,exactGrid,suffix,paid,invariant,improved⟩ := window
  obtain ⟨ν,pres,eq⟩ := ManuscriptPaths.realizes _ invariant
  exact ⟨grid,hn,split,exactGrid,suffix,paid,ν,pres,eq,eq.symm ▸ improved⟩

end
end BDC.EditedProcess
