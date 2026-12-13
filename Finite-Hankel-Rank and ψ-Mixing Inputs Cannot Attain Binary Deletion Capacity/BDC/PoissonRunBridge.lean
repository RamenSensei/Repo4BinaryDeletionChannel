import BDC.PoissonEntropyLimit
import BDC.NumeralRunLimit

/-! Combining the unmarked alternating binary output channel with the explicit
finite Poisson entropy certificate. -/
namespace BDC.PoissonRunBridge
open BDC.PoissonEntropyLimit BDC.AlternatingEntropy BDC.NumeralRuns BDC.RowSplit BDC.Rate Finset Filter
open scoped BigOperators Classical
noncomputable section

/-- The finite combinatorial estimate supplied by the alternating-run entropy
calculation. This premise involves only finite sets and an encoded unmarked
word. It makes no reference to the Poisson law or channel capacity. -/
def RunBound : Prop := ∀ M : ℕ, 0<M → ∀ z : Fin (M+1)→ℝ, (∀ k,0≤z k) → (∑ k,z k=1) →
  0<z 0 → z 0<1 → ∀ n : ℕ, ((n-7:ℕ):ℝ)*burn (z 0) (H1 z) (H2 z) ≤
    entropy (Subadditivity.push AlternatingRuns.encoded (iid n z))

theorem from_counts (encoded : RunBound) {I : Type} [Fintype I] (B : ℕ) (w lam : I→ℝ)
    (wn : ∀ i,0≤w i) (wt : ∑ i,w i=1) (lp : ∀ i,0<lam i) {d : ℝ} (hd : 0≤d) (hd1 : d<1) :
    witness B w lam ≤ capacity d*(∑ i,w i*lam i)/(1-d) := by
  have rate := sub_pos.mpr hd1
  have large : ∀ᶠ M : ℕ in atTop, ∀ i, lam i < (1-d)*M := by
    apply Filter.eventually_all.mpr;intro i
    obtain ⟨L,hL⟩:=exists_nat_gt (lam i/(1-d))
    filter_upwards [eventually_ge_atTop L] with M hm
    exact (mul_comm (1-d) (M:ℝ)) ▸ (div_lt_iff₀ rate).mp (hL.trans_le (by exact_mod_cast hm))
  have wpos : ∃ i, 0<w i := by
    by_contra! h
    have zero := sum_eq_zero (s:=univ) (fun i _ => le_antisymm (h i) (wn i));linarith
  apply capacity_bound B w lam wn wt lp d
  filter_upwards [large,eventually_gt_atTop (0:ℕ)] with M budget hm
  let r (i : I) := lam i/M
  let z := law w M r
  have mp : (0:ℝ)<M := Nat.cast_pos.mpr hm
  have rpos (i) : 0<r i := div_pos (lp i) mp
  have rlt (i) : r i<1 := (div_lt_one mp).mpr ((budget i).trans_le (by nlinarith [mul_nonneg hd mp.le]))
  have nz (k : Fin (M+1)) : 0≤z k := sum_nonneg (fun i _ => mul_nonneg (wn i)
    (BDC.AntiConcentration.atom_nonneg _ _ (sub_nonneg.mpr (rlt i).le) (rpos i).le M k.val))
  have total : ∑ k,z k=1 := by
    dsimp only [z,law,Subadditivity.mix]
    rw [sum_comm];simp only [←mul_sum]
    have each (i) : ∑ k, bin M (r i) k=1 := by
      rw [show (∑ k,bin M (r i) k)=∑ j ∈ range (M+1), BDC.Channel.binMass (1-r i) (r i) M j from
        Fin.sum_univ_eq_sum_range _ _];exact BDC.AntiConcentration.sum_atom _ _ (by ring) _
    simp only [each,mul_one,wt]
  have atom (i) (k : Fin (M+1)) : 0<bin M (r i) k := by
    unfold bin
    rw [BDC.AntiConcentration.bin_formula]
    have cp : (0:ℝ)<M.choose k.val := by exact_mod_cast Nat.choose_pos (by omega : k.val≤M)
    exact mul_pos (mul_pos cp (pow_pos (rpos i) _)) (pow_pos (sub_pos.mpr (rlt i)) _)
  have positive (k : Fin (M+1)) : 0<z k := by
    obtain ⟨i,hi⟩:=wpos
    exact (mul_pos hi (atom i k)).trans_le (single_le_sum (s:=univ) (fun j _ => mul_nonneg (wn j) (atom j k).le) (mem_univ i))
  have qlt : z 0<1 := by
    rw [Fin.sum_univ_succ] at total
    let j : Fin M := ⟨0,hm⟩
    have sumPos : 0<∑ i : Fin M,z i.succ := (positive j.succ).trans_le (single_le_sum (fun k _ => nz k.succ) (mem_univ j))
    linarith
  exact from_entropy hd hd1 w wn wt M hm lam (fun i => (lp i).le) (fun i => (budget i).le) _ 7
    (encoded M hm z nz total (positive 0) qlt)

end
end BDC.PoissonRunBridge
