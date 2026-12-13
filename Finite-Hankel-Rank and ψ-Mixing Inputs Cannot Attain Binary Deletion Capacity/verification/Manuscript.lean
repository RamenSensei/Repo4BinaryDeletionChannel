import BDC

/-! Reader-side specification checks against the actual channel, independent
of the short aliases used for the top-level manuscript statements. -/
namespace BDC.Acceptance
open BDC.Cylinders BDC.Source BDC.Rate BDC.Information BDC.Thinning Filter Set
open scoped Topology

example {d : ℝ} (hd : 0<d) (hd1 : d<1) : Operational.Achievable d (capacity d) :=
  Achievability.capacity_achievable hd hd1
example {d : ℝ} (hd : 0<d) (hd1 : d<1) : Operational.operationalCapacity d = capacity d :=
  Paper.operational_eq_capacity hd hd1
example {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family) (hP : Stationary P) (s : ℕ)
    (h : (hankelMatrix P).cRank ≤ s) : rate d P < Operational.operationalCapacity d := by
  rw [Paper.operational_eq_capacity hd hd1]
  exact Paper.finite_rank_nonattainment d hd hd1 P hP ⟨s,h⟩
example {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family) (hP : Stationary P) (h : PsiMixing P) :
    rate d P < Operational.operationalCapacity d := by
  rw [Paper.operational_eq_capacity hd hd1]
  exact Paper.psi_nonattainment d hd hd1 P hP h
example {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family) (hP : Stationary P) :
    ∃ Q : Family, Stationary Q ∧ (∀ w, mass Q w = retained d P w) ∧
        (hankelMatrix Q).cRank = (hankelMatrix P).cRank :=
  PrefixOperators.exists_retained_same_rank P hP d hd.le hd1
example {d : ℝ} (hd : 0<d) (hd1 : d<1) {s : ℕ} (hs : 1≤s) : 0<RankApprox.gap d s :=
  Paper.rank_gap_pos hd hd1 hs
example {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (m : ℕ) (hm : 0<m) :
    RankApprox.gap d (m*2^m) ≤ IndependentBlocks.cost d (1-d) m / m :=
  RankApprox.quantitative hd hd1 m hm
example {d : ℝ} (hd : 0≤d) (hd1 : d≤1) :
    AntitoneOn (RankApprox.gap d) (Set.Ici 1) ∧ Tendsto (RankApprox.gap d) atTop (𝓝 0) :=
  RankApprox.decreasing_to_zero hd hd1
example {d : ℝ} (hd : 0≤d) (hd1 : d≤1) :
    IsLUB {r : ℝ | ∃ P : Family, Stationary P ∧ PsiMixing P ∧ r=rate d P} (capacity d) :=
  Paper.psi_supremum hd hd1
example {d : ℝ} (hd : 0≤d) (hd1 : d≤1) :
    ∃ (P : Family) (μ : MeasureTheory.ProbabilityMeasure TwoSided.Path),
      Stationary P ∧ rate d P = capacity d ∧
      (∀ (s : ℤ) (n : ℕ) (x : Fin n → Bool),
       (μ : MeasureTheory.Measure TwoSided.Path).real (TwoSided.atom s x) = marginal P n x) ∧
      Ergodic TwoSided.shift μ := TwoSided.ergodic_maximizer hd hd1
example : capacity 0 = 1 ∧ capacity 1 = 0 := ⟨Endpoints.identity_capacity,Endpoints.delete_all_capacity⟩
end BDC.Acceptance

namespace BDC.Acceptance
open BDC.Rate BDC.TwoSided BDC.PathResults MeasureTheory
example {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (g : ℕ) {c C : ℝ} (hc : 0 < c) (hC : c ≤ C)
    (hne : ∃ μ : ProbabilityMeasure Path,
      MeasurePreserving shift μ μ ∧ Exterior.EventBounds μ g c C) :
    ∃ μ : ProbabilityMeasure Path, MeasurePreserving shift μ μ ∧
      Exterior.EventBounds μ g c C ∧ rate d (law μ) < Operational.operationalCapacity d ∧
      ∀ ν : ProbabilityMeasure Path, MeasurePreserving shift ν ν →
        Exterior.EventBounds ν g c C → rate d (law ν) ≤ rate d (law μ) :=
  BDC.ManuscriptPaths.tit_corollary_two_attained hd hd1 g hc hC hne

example {d : ℝ} (hd : 0<d) (hd1 : d<1) (μ : ProbabilityMeasure Path)
    (p : MeasurePreserving shift μ μ) (mx : Exterior.PsiMixing μ) :
    rate d (PathResults.law μ) < Operational.operationalCapacity d := PathResults.psi_gap hd hd1 μ p mx
example {d : ℝ} (hd : 0≤d) (hd1 : d≤1) :
    Operational.operationalCapacity d = capacity d := Operational.all_parameters hd hd1
end BDC.Acceptance

namespace BDC.Acceptance
open BDC.Cylinders BDC.Source BDC.Rate BDC.Information BDC.Thinning
open BDC.CyclicGeometry BDC.TwoSided BDC.CyclicPath MeasureTheory Filter
open scoped Topology
/-- No positive-mass assumption on the two letters in the retained bounds. -/
example {P : Family} (st : Stationary P) (S : System P) {d : ℝ} (hd : 0<d) (hd1 : d<1) :
    ∃ K : ℝ, 1≤K ∧ ∀ u v, retained d P u*retained d P v/K ≤ retained d P (u++v) ∧
        retained d P (u++v) ≤ K*retained d P u*retained d P v := by
  obtain ⟨K,hK,h,_⟩ := RetainedComplete.lemma_two S st hd hd1
  exact ⟨K,hK,h⟩

example {P : Family} (S : System P) (i : Fin S.h) :
    ∃ μ : ProbabilityMeasure (ℤ → Bool),
      (∀ s n (a : Raw n), (μ:Measure Path).real (atom s a)=marginal (S.phases (phaseAt S i s)) n a) ∧
      ∀ k : ℕ, 0<k → S.h ∣ k → Ergodic shift^[k] μ := TwoSidedPowers.phase_exists S i

example {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {P : Family} (S : PhaseInformation.PhaseLaw P)
    (i : Fin S.h) :
    Tendsto (fun n : ℕ => mutualInfoBits d (1-d) (marginal (S.phases i) n)/n)
      atTop (𝓝 (rate d P)) := PhaseInformation.phase_information_limit hd hd1 S i

example {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P)
    (st : Stationary P) (hr : 0<rate d P) :
    ∃ B b : ℝ, 0<B ∧ 0<b ∧ ∀ right : Bool, ∃ A : ℕ, 0<A ∧
      let dec := if right then Bidirectional.rightDecoder hd1.le P A else Estimator.estimate d hd1.le P A
      Bidirectional.Tail S d right dec B b ∧
        SignedCutEntropy.EquationSix S d right dec (Real.log 3/Real.log 2+B/(1-Real.exp (-b))) :=
  SignedCutEntropy.localization hd hd1 S st hr
end BDC.Acceptance

namespace BDC.Acceptance
open BDC.TwoSided MeasureTheory Filter
open scoped Topology
example (μ : ProbabilityMeasure (ℤ → Bool)) (st : MeasurePreserving shift μ μ)
    (g : ℕ) {c C : ℝ} (hc : 0<c) (hC : c≤C) (h : Exterior.EventBounds μ g c C) :
    Tendsto (Exterior.coefficient μ) atTop (𝓝 0) := BradleyBinary.coefficient_limit μ st g hc hC h
end BDC.Acceptance

namespace BDC.Acceptance
example (d : ℝ) (hd : 0≤d) (hd1 : d≤1) :
    (1-d)/9 ≤ Operational.operationalCapacity d := NumericalCapacity.operational hd hd1
end BDC.Acceptance

namespace BDC.Acceptance
open BDC.PathResults BDC.TwoSided MeasureTheory
example {d : ℝ} (hd : 0<d) (h1 : d<1) {s : ℕ} (hs : 1≤s) :
    ∃ μ : ProbabilityMeasure (ℤ → Bool), MeasurePreserving shift μ μ ∧ (matrix μ).cRank ≤ s ∧
      Rate.rate d (law μ) < Operational.operationalCapacity d ∧
      ∀ ν : ProbabilityMeasure (ℤ → Bool), MeasurePreserving shift ν ν → (matrix ν).cRank ≤ s →
        Rate.rate d (law ν) ≤ Rate.rate d (law μ) := (ManuscriptPaths.isit_one hd h1).2.2 s hs
example {d : ℝ} (hd : 0<d) (h1 : d<1) {ε : ℝ} (he : 0<ε) :
    ∃ (k : ℕ) (Q : Cylinders.Family), 0<k ∧ VisibleMarkov.PrimitiveMarkov k Q ∧
      Operational.operationalCapacity d-ε<Rate.rate d Q ∧ Rate.rate d Q<Operational.operationalCapacity d :=
  MarkovApprox.capacity_approximation hd h1 he
end BDC.Acceptance

namespace BDC.Acceptance
open BDC.Rate BDC.Cylinders BDC.Information BDC.IndependentBlocks
/-- The measured raw-channel gain must pay the hidden binomial length. -/
example {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) {n : ℕ} (p : InputLaw n) (hn : 0 < n)
    (P : Family) (paid : n * rate d P + cost d (1-d) n < mutualInfoBits d (1-d) p.val) :
    Stationary (Corrections.blockStationary p hn) ∧ rate d P < rate d (Corrections.blockStationary p hn) :=
  Corrections.strict_stationary_improvement hd hd1 p hn P paid
end BDC.Acceptance


-- Closed applications with no hypotheses about the unknown gain, the score
-- comparison on edited paths, or the charge at an old cut.
namespace BDC.Acceptance
open BDC.Channel BDC.Information BDC.Source BDC.Rate BDC.Thinning
open BDC.Cylinders (Stationary Family mass)
open BDC.CyclicGeometry BDC.CyclicMean BDC.MeanScore BDC.CyclicVariation
open BDC.SupportEdit BDC.RawGrid BDC.CoupledEdit
open BDC.IndependentBlocks BDC.Corrections BDC.StationaryEditWindows Filter
noncomputable section

example {T : Family} {h q : ℕ} (period : 0 < h) {c C : ℝ}
    (comparison : ∀ j ≥ q, ∀ u v : Word, h ∣ u.length → h ∣ v.length →
      c * mass T u * mass T v ≤ joint T (h*j) u v ∧
      joint T (h*j) u v ≤ C * mass T u * mass T v) :
    Claims.AlignedBounds T h (h*q) c C :=
  SharpGain.from_block_gaps period comparison

example {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    {P : Family} (S : System P) (st : Stationary P) (hr : 0 < rate d P)
    (L : ℕ) (aligned : S.h ∣ L) (large : S.G ≤ L)
    {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    ∃ B₆ remainder : ℝ, ∀ (i : Fin S.h) (J V : Word), J.length = V.length →
      S.h ∣ J.length → J ≠ V → 0 < mass (S.phases i) J → 0 < mass (S.phases i) V →
      ∀ k : ℕ,
        let n := k * (J.length + 2 * L)
        let T := S.phases i
        let θ := ε * min 1 (mass T V / mass T J)
        let Q := retained d P
        let score := rowScore d (1-d) Q
        let δ := score V - score J
        let p := editedWeights T k L J V θ
        let B₃ := Real.log ((S.C^2/S.c)/(S.c^2/S.C))/Real.log 2 +
          Real.log ((1+ε)/(1-ε))/Real.log 2
        (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧
        EditRefinement.gridCost T k L J V θ ≤ k * B₃ * θ * mass T J ∧
        mean d T Q n + k * (θ * mass T J) * (δ - B₆) ≤
          ∑ x, p x * score (List.ofFn x) ∧
        n * rate d P - remainder + k * (θ * mass T J) * (δ - B₆ - B₃) ≤
          mutualInfoBits d (1-d) p :=
  SharpGain.sharp_grid_gain hd hd1 S st hr L aligned large he he1

example {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    {P : Family} (S : System P) (st : Stationary P) (hr : 0 < rate d P)
    (i : Fin S.h) (L : ℕ) (aligned : S.h ∣ L) (large : S.G ≤ L)
    {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    ∃ (J V : Word) (θ inc M : ℝ), J.length = V.length ∧ S.h ∣ J.length ∧ J ≠ V ∧
      0 < mass (S.phases i) J ∧ 0 < mass (S.phases i) V ∧ 0 < θ ∧ θ < 1 ∧
      θ = ε * min 1 (mass (S.phases i) V / mass (S.phases i) J) ∧
      0 < J.length + 2*L ∧ 0 < inc ∧ ∀ k : ℕ,
        let w := J.length + 2*L
        let weights := editedWeights (S.phases i) k L J V θ
        (∀ x, 0 ≤ weights x) ∧ (∑ x, weights x) = 1 ∧
          (k*w:ℕ) * rate d P + (k:ℝ) * inc - M ≤ mutualInfoBits d (1-d) weights :=
  SharpGain.positive_grids hd hd1 S st hr i L aligned large he he1

example {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family}
    (S : System P) (hP : Stationary P) (positive : 0<rate d P) (i : Fin S.h)
    (L : ℕ) (aligned : S.h ∣ L) (large : S.G ≤ L)
    {ε : ℝ} (he : 0<ε) (he1 : ε<1) :
    ∃ (J V : Word) (θ : ℝ), J.length=V.length ∧ S.h ∣ J.length ∧ J≠V ∧
      0<mass (S.phases i) J ∧ 0<mass (S.phases i) V ∧ 0<θ ∧ θ<1 ∧
      θ=ε*min 1 (mass (S.phases i) V/mass (S.phases i) J) ∧
      ∀ᶠ n : ℕ in atTop, let w := J.length+2*L; let k := coveringCells n w
        ∃ (grid : InputLaw (k*w)) (hn : 0<n) (split : n+(k*w-n)=k*w),
          grid.val=editedWeights (S.phases i) k L J V θ ∧ k*w-n<w ∧
          let p := takePrefix split grid
          n*rate d P+cost d (1-d) n < mutualInfoBits d (1-d) p.val ∧
          Stationary (blockStationary p hn) ∧ rate d P < rate d (blockStationary p hn) :=
  StationaryEditWindows.aligned_windows hd hd1 S hP positive i L aligned large he he1

-- In particular, the buffer selected in the paper always meets both conditions.
example {d : ℝ} (hd : 0 < d) (hd1 : d < 1) {P : Family}
    (S : System P) (st : Stationary P) (pos : 0 < rate d P)
    (i : Fin S.h) {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    let L := S.G + 2*S.h
    ∃ (J V : Word) (θ : ℝ), S.h ∣ J.length ∧ S.h ∣ L ∧ J ≠ V ∧ 0 < θ ∧ θ < 1 ∧
      ∀ᶠ n : ℕ in atTop, ∃ (p : InputLaw n) (hn : 0 < n),
        n*rate d P + cost d (1-d) n < mutualInfoBits d (1-d) p.val ∧
        Stationary (blockStationary p hn) ∧ rate d P < rate d (blockStationary p hn) := by
  let L := S.G + 2*S.h
  have div : S.h ∣ L := dvd_add S.divisible (dvd_mul_left _ _)
  obtain ⟨J,V,θ,_,hj,ne,_,_,ht,h1,_,windows⟩ :=
    aligned_windows hd hd1 S st pos i L div (Nat.le_add_right _ _) he he1
  refine ⟨J,V,θ,hj,div,ne,ht,h1,?_⟩
  filter_upwards [windows] with n window
  obtain ⟨grid,hn,split,_,_,paid,stat,better⟩ := window
  exact ⟨takePrefix split grid,hn,paid,stat,better⟩
end
end BDC.Acceptance
