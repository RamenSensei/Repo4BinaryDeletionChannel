import BDC.Endpoints
import BDC.Consequences

namespace BDC.Operational
open BDC.Information BDC.Channel BDC.Rate Filter

/-- Send every binary raw word as a different message through the identity
channel. The inverse decoder is total on all finite received words. -/
theorem identity_achievable : Achievable 0 1 := by
  classical
  intro ε he
  filter_upwards [eventually_gt_atTop 0] with n hn
  let M := Fintype.card (Raw n)
  let e := Fintype.equivFin (Raw n)
  have pos : 0<M := Fintype.card_pos
  let enc : Fin M → Raw n := e.symm
  let dec (y : Word) : Fin M := if h : ∃ x : Raw n, List.ofFn x=y then e h.choose else ⟨0,pos⟩
  have inv (i : Fin M) : dec (List.ofFn (enc i))=i := by
    have h : ∃ x : Raw n, List.ofFn x=List.ofFn (enc i) := ⟨_,rfl⟩
    dsimp only [dec];rw [dif_pos h,List.ofFn_injective h.choose_spec]
    exact e.apply_symm_apply _
  refine ⟨M,pos,enc,dec,?_,?_⟩
  · simpa [avgError,Endpoints.keep_all,inv] using he.le
  · have card : M=2^n := by simp [M,Fintype.card_pi]
    have n0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    have lg := Real.log_pos (by norm_num : (1:ℝ)<2)
    rw [bits,card,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,mul_div_cancel_right₀ _ lg.ne',div_self n0]
    linarith

theorem all_parameters {d : ℝ} (hd : 0≤d) (hd1 : d≤1) :
    operationalCapacity d = capacity d := by
  rcases hd.eq_or_lt with rfl|h
  · exact operational_eq_of_achievable le_rfl (by norm_num) (Endpoints.identity_capacity ▸ identity_achievable)
  rcases hd1.eq_or_lt with rfl|h1
  · exact operational_eq_of_achievable (by norm_num) le_rfl (Endpoints.delete_all_capacity ▸ achievable_zero 1)
  exact Paper.operational_eq_capacity h h1
end BDC.Operational
