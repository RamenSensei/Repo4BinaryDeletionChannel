import BDC.RankApprox
import BDC.ResetRate
import BDC.ResetMix
import BDC.Paper

namespace BDC.Paper
open BDC.Rate BDC.Cylinders BDC.Source BDC.RankApprox BDC.Claims Filter Set
open scoped Topology
noncomputable section

/-- At every requested accuracy a stationary ψ-mixing law exists. The
regeneration probability can be chosen after the finite-rank approximant. -/
theorem psi_approaches {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {ε : ℝ} (hε : 0<ε) :
    ∃ Q : Family, Stationary Q ∧ PsiMixing Q ∧ capacity d-ε<rate d Q := by
  have he := half_pos hε
  obtain ⟨s,hs,small⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((decreasing_to_zero hd hd1).2.eventually_lt_const he)).exists
  obtain ⟨P,hP,hr,ep,_⟩ := rankOptimum_attained hd hd1 hs
  obtain ⟨δ,hδ,lo⟩ := ResetRate.approximates hd hd1 he
  let θ := min δ 1 / 2
  have pos : 0<θ := half_pos (lt_min hδ zero_lt_one)
  have th1 : θ<1 := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_right ..)
  have thd : θ<δ := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left ..)
  let Q:=Reset.family θ P hP pos.le th1.le
  have hQ := Reset.stationary θ P hP pos.le th1.le
  refine ⟨Q,hQ,Reset.psi P hP pos th1 ((minorsVanish_iff_hankelRank_le s P).mpr hr),?_⟩
  have h := lo pos th1 thd P Q hP hQ (Reset.renewal θ P hP pos.le th1.le)
  rw [gap,ep] at small;linarith

theorem psi_supremum {d : ℝ} (hd : 0≤d) (hd1 : d≤1) :
    IsLUB {r : ℝ | ∃ P : Family, Stationary P ∧ PsiMixing P ∧ r=rate d P} (capacity d) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨P,hP,_,rfl⟩;exact rate_le_capacity hd hd1 P hP
  · intro r hr;by_contra! h
    obtain ⟨Q,st,mx,lt⟩ := psi_approaches hd hd1 (sub_pos.mpr h)
    have b := hr (show rate d Q ∈ {r : ℝ | ∃ P : Family, Stationary P ∧ PsiMixing P ∧ r=rate d P} from ⟨Q,st,mx,rfl⟩)
    linarith

end
end BDC.Paper
