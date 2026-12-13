import BDC.Capacity
import BDC.ShiftAverage
import BDC.PrefixOperators

/-! Specifications for the top-level manuscript claims. A definition of a
proposition does not supply a proof. verification/PaperGate.lean requires
declarations that inhabit each of these specific propositions. -/
namespace BDC.Claims
open BDC.Cylinders BDC.Source BDC.Rate BDC.Thinning BDC.ShiftAverage
open Filter Set
open scoped BigOperators
noncomputable section

/-- The gap hypothesis on an aligned block alphabet. Gap length and the word
lengths here are measured in raw sites; all three are multiples of h. -/
def AlignedBounds (P : Family) (h g : ℕ) (c C : ℝ) : Prop :=
  ∀ j ≥ g, h ∣ j → ∀ u v : Word, h ∣ u.length → h ∣ v.length →
    c * mass P u * mass P v ≤ joint P j u v ∧ joint P j u v ≤ C * mass P u * mass P v

/-- A uniform cyclic mixture of one-sided cylinder laws. The shift advances
the phase even when the period exceeds one. -/
def CyclicComparison (P : Family) : Prop :=
  ∃ h : ℕ, ∃ hh : 0 < h, ∃ phases : Fin h → Family,
    (∀ i, OneSided (mass (phases i))) ∧
    (∀ i w, shiftOp (mass (phases i)) w =
      mass (phases ⟨(i.val+1)%h, Nat.mod_lt _ hh⟩) w) ∧
    (∀ w, mass P w = (∑ i, mass (phases i) w) / h) ∧
    (∀ i, ∃ g c C, 0 < c ∧ c ≤ C ∧ AlignedBounds (phases i) h g c C)

/-- TIT Theorem 1, ordinary case. A one-gap positive lower comparison
also excludes any nontrivial invariant event (TIT Corollary 2). -/
def ProductNonattainment : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → ∀ P : Family, Stationary P →
    (∃ g c C, 0 < c ∧ c ≤ C ∧ ProductBounds P g c C) → rate d P < capacity d

def CyclicNonattainment : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → ∀ P : Family, Stationary P → CyclicComparison P → rate d P < capacity d

def PsiNonattainment : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → ∀ P : Family, Stationary P → PsiMixing P → rate d P < capacity d

def FiniteRankNonattainment : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → ∀ P : Family, Stationary P →
    (∃ s : ℕ, (hankelMatrix P).cRank ≤ s) → rate d P < capacity d

def UniformRankGap : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → ∀ s : ℕ, 1 ≤ s → ∃ κ : ℝ, 0 < κ ∧
    ∀ P : Family, Stationary P → (hankelMatrix P).cRank ≤ s → rate d P ≤ capacity d - κ

def MaximizersInfiniteRank : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → ∀ P Q : Family, Stationary P → rate d P = capacity d →
    (∀ w, mass Q w = retained d P w) →
    ∀ s : ℕ, (↑s : Cardinal) < (hankelMatrix P).cRank ∧ (↑s : Cardinal) < (hankelMatrix Q).cRank

/-- The best stationary rank-s rate used in TIT Theorem 3. -/
def rankOptimum (d : ℝ) (s : ℕ) : ℝ :=
  sSup {z | ∃ P : Family, Stationary P ∧ (hankelMatrix P).cRank ≤ s ∧ rate d P = z}

/-- Whole one-sided laws may vary with n; the empty word, positivity and all
right cylinder identities are required of each law. -/
def NonstationaryGap : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → ∀ s : ℕ, 1 ≤ s →
    rankOptimum d s < capacity d ∧ ∀ P : ℕ → Family,
    (∀ n, OneSided (mass (P n))) → (∀ n, (hankelMatrix (P n)).cRank ≤ s) →
    limsup (fun n : ℕ => blockInfo d (P n) n / n) atTop ≤ rankOptimum d s

def CommonProductGap : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → ∀ g : ℕ, ∀ c C : ℝ, 0 < c → c ≤ C →
    ∃ κ : ℝ, 0 < κ ∧ ∀ P : Family, Stationary P → ProductBounds P g c C →
      rate d P ≤ capacity d - κ

theorem psi_of_product (exclusion : ProductNonattainment) : PsiNonattainment := by
  intro d hd h1 P hP h
  exact exclusion d hd h1 P hP (psi_one_gap P h)

theorem uniform_of_pointwise (exclusion : FiniteRankNonattainment) : UniformRankGap := by
  intro d hd h1 s _
  obtain ⟨κ,hκ,h⟩ := rankGap_of_strict hd.le h1.le s fun P hP hr =>
    exclusion d hd h1 P hP ⟨s,(minorsVanish_iff_hankelRank_le s P).mp hr⟩
  exact ⟨κ,hκ,fun P hP hs => h P hP ((minorsVanish_iff_hankelRank_le s P).mpr hs)⟩

theorem infinite_of_pointwise (exclusion : FiniteRankNonattainment) : MaximizersInfiniteRank := by
  intro d hd h1 P Q hP e hQ s
  have hp : ¬ (hankelMatrix P).cRank ≤ s := fun hs =>
    (exclusion d hd h1 P hP ⟨s,hs⟩).ne e
  have hqr := BDC.PrefixOperators.retained_rank_bound_iff P Q hP d hd.le h1 hQ s
  exact ⟨lt_of_not_ge hp,lt_of_not_ge (fun h => hp (hqr.mp h))⟩

end
end BDC.Claims
