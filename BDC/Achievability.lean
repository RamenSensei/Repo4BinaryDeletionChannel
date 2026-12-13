import BDC.RankApprox
import BDC.Operational
import BDC.UnmarkedPacking

/-! Integer codebook sizes and the all-blocklength limit for unmarked codes. -/
namespace BDC.Achievability
open BDC.Channel BDC.Information BDC.Rate BDC.Operational Filter
open scoped Topology
noncomputable section

private theorem round_code (R L : ℝ) (hR : 0 ≤ R) (hL : L = Real.log 2)
    (n : ℕ) (hn : 0<n) :
    let M := ⌈Real.exp ((n:ℝ)*R*L)⌉₊
    0<M ∧ (M:ℝ) ≤ 2*Real.exp ((n:ℝ)*R*L) ∧ R ≤ bits M/n := by
  let Lpos : 0<L := hL ▸ Real.log_pos (by norm_num)
  let E := Real.exp ((n:ℝ)*R*L)
  have he : 0<E := Real.exp_pos _
  have ge : 1≤E := Real.one_le_exp (by positivity)
  have hc := Nat.ceil_lt_add_one he.le
  have lg := Real.log_le_log he (Nat.le_ceil E)
  change Real.log (Real.exp ((n:ℝ)*R*L)) ≤ _ at lg
  rw [Real.log_exp] at lg
  refine ⟨Nat.ceil_pos.mpr he, by change (⌈E⌉₊:ℝ) ≤ 2*E; linarith, ?_⟩
  apply (le_div_iff₀ (by exact_mod_cast hn : 0<(n:ℝ))).mpr
  unfold bits
  rw [← hL]
  apply (le_div_iff₀ Lpos).mpr
  simpa only [mul_comm R (n:ℝ)] using lg

private theorem collision_bound {d R L η c : ℝ} {m : ℕ} (p : InputLaw m)
    (hR : 0≤R) (hL : 0≤L) (eL : Real.log 2 = L)
    (margin : (m:ℝ)*R*L + Real.log (m+1:ℝ) -
        (mutualInfoBits d (1-d) p.val*L-η) ≤ -c)
    (k tail M : ℕ) (ht : tail≤m)
    (hM : (M:ℝ) ≤ 2*Real.exp (((k*m+tail:ℕ):ℝ)*R*L)) :
    (M:ℝ)*(m+1:ℝ)^k / Typical.threshold d p η k ≤
      (2*Real.exp ((m:ℝ)*R*L))*(Real.exp (-c))^k := by
  have hsub := add_le_add (mul_le_mul_of_nonneg_left margin (Nat.cast_nonneg k))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (tail:ℝ)≤m by exact_mod_cast ht) hR) hL)
  have ex : (((k*m+tail:ℕ):ℝ)*R*L + (k:ℝ)*Real.log (m+1:ℝ)) -
      (k:ℝ)*(mutualInfoBits d (1-d) p.val*L-η) ≤ (m:ℝ)*R*L + (k:ℝ)*(-c) := by
    push_cast
    linarith only [hsub]
  have poweq := Real.exp_nat_mul (Real.log (m+1:ℝ)) k
  rw [Real.exp_log (by positivity)] at poweq
  calc
    _ ≤ (2*Real.exp (((k*m+tail:ℕ):ℝ)*R*L))*(m+1:ℝ)^k / Typical.threshold d p η k := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM (by positivity)) (Real.exp_pos _).le
    _ = 2*Real.exp (((((k*m+tail:ℕ):ℝ)*R*L) + (k:ℝ)*Real.log (m+1:ℝ)) -
          (k:ℝ)*(mutualInfoBits d (1-d) p.val*L-η)) := by
      unfold Typical.threshold
      rw [eL,← poweq,Real.exp_sub,Real.exp_add]
      ring
    _ ≤ 2*Real.exp ((m:ℝ)*R*L + (k:ℝ)*(-c)) := by gcongr
    _ = _ := by rw [Real.exp_add,Real.exp_nat_mul];ring

/-- A threshold-packing estimate for the unmarked channel and the weak law
for true block pairs yield deterministic codes of every sufficiently large
length, including lengths with a partial trailing block. -/
theorem of_bounds {d : ℝ} (hd : 0<d) (hd1 : d<1)
    (tiny : ∀ (m : ℕ) (p : InputLaw m) (η : ℝ), 0<η →
      Tendsto (Typical.miss d p η) atTop (𝓝 0))
    (finite : ∀ (m : ℕ) (p : InputLaw m) (η : ℝ) (k tail M : ℕ), 0<M →
      ∃ enc : Fin M → Raw (k*m+tail), ∃ dec : Word → Fin M,
        avgError d enc dec ≤ Typical.miss d p η k + (M:ℝ)*(m+1:ℝ)^k / Typical.threshold d p η k) :
    Achievable d (capacity d) := by
  intro ε hε
  let L := Real.log 2
  have hL : 0<L := Real.log_pos (by norm_num)
  let R := capacity d-ε
  by_cases hR : R≤0
  · filter_upwards with n
    refine ⟨1,by decide,fun _ _ => false,fun _ => 0,?_,?_⟩
    · simpa [avgError, Subsingleton.elim (0 : Fin 1), expect_zero] using hε.le
    · simpa [bits,R] using hR
  have hRp : 0≤R := (lt_of_not_ge hR).le
  have small := BDC.MeanScore.log_length_per_site.eventually_lt_const
    (show 0<ε*L/4 by positivity)
  obtain ⟨m,hm,hl⟩ := ((eventually_gt_atTop (0:ℕ)).and small).exists
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  obtain ⟨p,hp,_⟩ := block_optimum d m
  have hcap := BDC.RankApprox.capacity_le_single hd.le hd1.le m hm
  rw [hp,le_div_iff₀ hmR] at hcap
  have ih := mul_le_mul_of_nonneg_right hcap hL.le
  have len := (div_lt_iff₀ hmR).mp hl
  let η := (m:ℝ)*ε*L/4
  let c := (m:ℝ)*ε*L/2
  have hη : 0<η := by dsimp [η];positivity
  have hc : 0<c := by dsimp [c];positivity
  have margin : (m:ℝ)*R*L + Real.log (m+1:ℝ) -
      (mutualInfoBits d (1-d) p.val*L-η) ≤ -c := by
    dsimp [R,η,c]
    linarith only [ih,len]
  let q := Real.exp (-c)
  have hq : q<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  let F := 2*Real.exp ((m:ℝ)*R*L)
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-c)).le hq).const_mul F
  have et := t.eventually_lt_const (show F*0 < ε/2 by linarith)
  have em := (tiny m p η hη).eventually_lt_const (show 0<ε/2 by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (em.and et)
  filter_upwards [eventually_ge_atTop (K*m),eventually_gt_atTop 0] with n hn hnpos
  let k := n/m
  let tail := n%m
  have hkt : k*m+tail=n := by simpa [k,tail,Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div n m
  have hk : K≤k := (Nat.le_div_iff_mul_le hm).mpr hn
  let M := ⌈Real.exp ((n:ℝ)*R*L)⌉₊
  obtain ⟨hM,upper,rate⟩ := round_code R L hRp rfl n hnpos
  have b := finite m p η k tail M hM
  rw [hkt] at b
  obtain ⟨enc,dec,herr⟩ := b
  refine ⟨M,hM,enc,dec,?_,rate⟩
  have coll := collision_bound p hRp hL.le rfl margin k tail M (Nat.mod_lt n hm).le (hkt ▸ upper)
  obtain ⟨hmk,hek⟩ := hK k hk
  change F*q^k < ε/2 at hek
  change _ ≤ F*q^k at coll
  linarith

theorem of_finite_bound {d : ℝ} (hd : 0<d) (hd1 : d<1)
    (finite : ∀ (m : ℕ) (p : InputLaw m) (η : ℝ) (k tail M : ℕ), 0<M →
      ∃ enc : Fin M → Raw (k*m+tail), ∃ dec : Word → Fin M,
        avgError d enc dec ≤ Typical.miss d p η k + (M:ℝ)*(m+1:ℝ)^k / Typical.threshold d p η k) :
    Achievable d (capacity d) :=
  of_bounds hd hd1 (fun m p _ hη => Typical.tiny hd.le hd1.le m p hη) finite

theorem capacity_achievable {d : ℝ} (hd : 0<d) (hd1 : d<1) : Achievable d (capacity d) :=
  of_finite_bound hd hd1 (BDC.UnmarkedPacking.finite hd.le hd1.le)

end
end BDC.Achievability
