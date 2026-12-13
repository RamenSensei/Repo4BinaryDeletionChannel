import BDC.NumeralRuns
import BDC.MeanScore
import BDC.AlternatingEntropyDefinitions

/-! Removing the length overhead with the binomial run cap fixed. -/
namespace BDC.NumeralRuns
open BDC.Rate BDC.RowSplit BDC.Subadditivity BDC.Information Finset Filter
open scoped Classical Topology
noncomputable section

private theorem length_penalty {M : ℕ} (hm : 0<M) :
    Tendsto (fun n : ℕ=>2*bits (n*M+1:ℝ)/n) atTop (𝓝 0) := by
  have go : Tendsto (fun n : ℕ=>n*M) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ=>n) (fun n=>Nat.le_mul_of_pos_right _ hm) tendsto_id
  have t := ((MeanScore.log_length_per_site.comp go).mul_const ((2:ℝ)*M)).div_const (Real.log 2)
  simp only [zero_mul,zero_div] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change (Real.log (((n*M:ℕ):ℝ)+1)/((n*M:ℕ):ℝ)*(2*M))/Real.log 2 = _
  rw [Nat.cast_mul]
  have mp : (M:ℝ)≠0 := Nat.cast_ne_zero.mpr hm.ne'
  have np : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold bits;field_simp

/-- A lower bound on the asymptotic entropy per segment of the actual
unmarked retained stream gives a capacity lower bound for any dictionary. -/
theorem asymptotic {I : Type} [Fintype I] {d : ℝ} (hd : 0≤d) (hd1 : d<1) (p : I→ℝ)
    (pn : ∀ i,0≤p i) (pt : ∑ i,p i=1) (M : ℕ) (hm : 0<M) (lam : I→ℝ)
    (ln : ∀i,0≤lam i) (budget : ∀i,lam i≤(1-d)*M) (H : ℝ)
    (lower : ∀ δ:ℝ,0<δ → ∀ᶠ n:ℕ in atTop,
      H-δ≤entropy (push AlternatingRuns.encoded (iid n (law p M (fun i=>lam i/M))))/n) :
    H - (∑i,p i*entropy (bin M (lam i/M))) ≤ capacity d*(∑i,p i*lam i)/(1-d) := by
  let C := capacity d*(∑i,p i*lam i)/(1-d)
  let A := ∑i,p i*entropy (bin M (lam i/M))
  have top := (tendsto_const_nhds (x:=C+A)).add (length_penalty hm)
  simp only [add_zero] at top
  by_contra! h
  let δ := (H-A-C)/2
  have pos : 0<δ := by dsimp [δ,A,C];linarith
  obtain ⟨n,hn,lo,hi⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((lower δ pos).and (top.eventually_lt_const (show C+A<H-δ by dsimp [δ];linarith)))).exists
  have b := finite_lambda hd hd1 p pn pt n M hm lam ln budget
  have np : (0:ℝ)<n := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ np] at lo
  change _ - (n:ℝ)*A ≤ n*C + _ at b
  change C+A+2*bits (n*M+1:ℝ)/n<H-δ at hi
  have small : 2*bits (n*M+1:ℝ)<(H-δ-(C+A))*n := (div_lt_iff₀ np).mp (by linarith)
  nlinarith only [lo,b,small]

/-- A constant number of discarded segments does not affect the limit.
Here every finite lower bound uses the same iid count law and the same
decoded binary word as in the actual deletion experiment. -/
theorem from_entropy {I : Type} [Fintype I] {d : ℝ} (hd : 0≤d) (hd1 : d<1) (p : I→ℝ)
    (pn : ∀ i,0≤p i) (pt : ∑ i,p i=1) (M : ℕ) (hm : 0<M) (lam : I→ℝ)
    (ln : ∀i,0≤lam i) (budget : ∀i,lam i≤(1-d)*M) (H : ℝ) (b : ℕ)
    (lower : ∀ n : ℕ, ((n-b:ℕ):ℝ)*H≤entropy (push AlternatingRuns.encoded (iid n (law p M (fun i=>lam i/M))))) :
    H - (∑i,p i*entropy (bin M (lam i/M))) ≤ capacity d*(∑i,p i*lam i)/(1-d) := by
  apply asymptotic hd hd1 p pn pt M hm lam ln budget H
  intro δ hp
  have t := tendsto_const_div_atTop_nhds_zero_nat ((b:ℝ)*H)
  filter_upwards [t.eventually_lt_const hp,eventually_ge_atTop b,eventually_gt_atTop (0:ℕ)] with n sm nb nt
  have np : (0:ℝ)<n := Nat.cast_pos.mpr nt
  rw [div_lt_iff₀ np] at sm
  apply (le_div_iff₀ np).mpr
  have f := lower n
  rw [Nat.cast_sub nb] at f
  nlinarith only [sm,f]

end
end BDC.NumeralRuns
