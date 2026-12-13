import BDC.Tiling

namespace BDC.Sliding
open BDC.Rate BDC.Cylinders BDC.Source BDC.Information BDC.ShiftAverage BDC.Claims
open Filter Set
open scoped Topology
noncomputable section

/-- TIT Theorem 3's shift-averaging comparison, unconditionally for the actual
deletion channel. The varying one-sided laws need no stationarity. -/
theorem nonstationary_le_stationary {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (s : ℕ) (hs : 1 ≤ s)
    (P : ℕ → Family) (hp : ∀ n, OneSided (mass (P n)))
    (hr : ∀ n, (hankelMatrix (P n)).cRank ≤ s) :
    limsup (fun n : ℕ => blockInfo d (P n) n / n) atTop ≤ rankOptimum d s := by
  let u := fun n : ℕ => blockInfo d (P n) n / n
  have ub : IsBoundedUnder (· ≤ ·) atTop u := by
    refine ⟨blockCapacity d 1, (eventually_gt_atTop 0).mono fun n hn => ?_⟩
    change blockInfo d (P n) n / n ≤ _
    exact (div_le_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).mpr
      (by rw [mul_comm (blockCapacity d 1)]; exact linear_upper hd hd1 _ (hp n) n)
  have lower : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨0,fun n =>
    div_nonneg (info_nonneg hd hd1 _ (hp n) n) (Nat.cast_nonneg n)⟩
  obtain ⟨p,hpmono,hlim⟩ := (MapClusterPt.limsup lower.isCoboundedUnder_le ub).tendsto_subseq
  let len := fun i : ℕ => p (i+1)
  have pos (i : ℕ) : 0 < len i := (Nat.zero_le (p i)).trans_lt (hpmono (Nat.lt_succ_self i))
  have infL : Tendsto len atTop atTop := hpmono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  obtain ⟨Q,σ,hσ,hQ,hrQ,hav⟩ := exists_stationary_subseq s (fun i => P (len i))
    (fun i => hp _) (fun i => (minorsVanish_iff_hankelRank_le s _).mpr (hr _)) len pos infL
  let l := fun j => len (σ j)
  have linf : Tendsto l atTop atTop := infL.comp hσ.tendsto_atTop
  have limu : Tendsto (fun j => u (l j)) atTop (𝓝 (limsup u atTop)) :=
    (hlim.comp (tendsto_add_atTop_nat 1)).comp hσ.tendsto_atTop
  have below : limsup u atTop ≤ rate d Q := by
    apply le_ciInf
    intro k
    let m := k+1
    have e : Tendsto (fun j => (2*m*blockCapacity d 1)/(l j : ℝ)) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp linf).const_div_atTop _
    have cont := (continuous_blockInfo d m).continuousAt.tendsto.comp hav
    have cov := e.add (cont.div_const (m:ℝ))
    have ev := linf.eventually_ge_atTop m
    have bd := le_of_tendsto_of_tendsto limu cov (ev.mono fun j hj =>
      tiling_bound hd hd1 (P (l j)) (hp _) _ m (pos _) (Nat.succ_pos k) hj)
    simpa [m] using bd
  obtain ⟨best,_,_,e,maximal⟩ := rankOptimum_attained hd hd1 hs
  exact below.trans ((maximal Q hQ ((minorsVanish_iff_hankelRank_le s Q).mp hrQ)).trans_eq e.symm)

theorem nonstationary_of_pointwise (exclusion : FiniteRankNonattainment) : NonstationaryGap := by
  intro d hd h1 s hs
  obtain ⟨best,hP,hr,e,_⟩ := rankOptimum_attained hd.le h1.le hs
  exact ⟨e.trans_lt (exclusion d hd h1 best hP ⟨s,hr⟩),
    fun P hp hr => nonstationary_le_stationary hd.le h1.le s hs P hp hr⟩

end
end BDC.Sliding
