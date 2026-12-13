import BDC.RestrictedMax
import BDC.Capacity

/-! The two degenerate channels in TIT Section IX, including their maximizing rates. -/
namespace BDC.Endpoints
open BDC.Channel BDC.Information BDC.Source BDC.Rate BDC.Cylinders BDC.Claims
open Filter Topology
noncomputable section

theorem keep_all (x : Channel.Word) (F : Channel.Word → ℝ) : expect 0 1 x F=F x := by
  induction x generalizing F with
  | nil => rfl
  | cons b x ih => simp [expect,ih]

theorem delete_all (x : Channel.Word) (F : Channel.Word → ℝ) : expect 1 0 x F=F [] := by
  induction x generalizing F with
  | nil => rfl
  | cons b x ih => simp [expect,ih]

theorem identity_info {n : ℕ} (p : Raw n → ℝ) :
    mutualInfoBits 0 1 p = ∑ x, -(p x * bits (p x)) := by
  classical
  rw [mutualInfoBits_eq_expectedLogRatio]
  unfold expectedLogRatio
  have recover (x : Raw n) : outputMass 0 1 p (List.ofFn x) = p x := by
    simp [outputMass,row,keep_all,List.ofFn_inj,mul_ite]
  simp [keep_all,row,recover,bits]

theorem erasure_info {n : ℕ} (p : Raw n → ℝ) (total : ∑ x,p x=1) :
    mutualInfoBits 1 0 p = 0 := by
  rw [mutualInfoBits_eq_expectedLogRatio]
  simp [expectedLogRatio,outputMass,row,delete_all,total]

private theorem uniform_log (n : ℕ) : bits ((1/2:ℝ)^n) = -(n:ℝ) := by
  have ne := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  simp [bits,Real.log_pow,ne]
  field_simp

theorem identity_fair_info (n : ℕ) : blockInfo 0 fairLaw n=n := by
  have uniform (x : Raw n) : marginal fairLaw n x=(1/2:ℝ)^n := by simp [marginal,mass,fairLaw]
  simp only [blockInfo,sub_zero,identity_info,uniform_log,uniform]
  simp [Fintype.card_pi]

theorem fair_exact_rank : (hankelMatrix fairLaw).cRank = 1 := by
  apply le_antisymm ((minorsVanish_iff_hankelRank_le 1 _).mp fair_rank_one)
  by_contra! h
  have zero : (hankelMatrix fairLaw).cRank ≤ (0:ℕ) := by simpa using Cardinal.lt_one_iff.mp h
  have absurd := (minorsVanish_iff_hankelRank_le 0 _).mpr zero (fun _ => []) (fun _ => [])
  simpa [hankelMinor,Matrix.det_fin_one,mass,fairLaw] using absurd

private theorem identity_bound {n : ℕ} (p : InputLaw n) : mutualInfoBits 0 1 p.val ≤ n := by
  let q := marginal fairLaw n
  have pos (x : Raw n) : 0<q x := by simp [q,marginal,mass,fairLaw]
  have base := Subadditivity.log_sum p.val q p.property.1 (fun x => (pos x).le) (fun x _ => pos x)
  have qt : ∑ x,q x=1 := marginal_total _ fair_stationary _
  simp only [qt,p.property.2,Subadditivity.term,Real.log_one,sub_self,mul_zero,
    Subadditivity.divNat,mul_sub,Finset.sum_sub_distrib] at base
  have val (x : Raw n) : Real.log (q x) = -(n:ℝ)*Real.log 2 := by
    simp [q,marginal,mass,fairLaw,Real.log_pow]
  simp only [val,←Finset.sum_mul,p.property.2,one_mul] at base
  rw [identity_info]
  simp only [bits,←mul_div_assoc,Finset.sum_neg_distrib,←Finset.sum_div,←neg_div]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  linarith

theorem fair_rate : rate 0 fairLaw=1 := by
  simp [rate,identity_fair_info,show ∀ n : ℕ,(n:ℝ)+1≠0 by intro n;positivity]

theorem identity_capacity : capacity 0=1 := by
  have eq (n : ℕ) : blockCapacity 0 n=n := by
    obtain ⟨p,hp,_⟩ := block_optimum 0 n
    apply le_antisymm
    · simpa [hp] using identity_bound p
    · have h := le_blockCapacity 0 n ⟨marginal fairLaw n,marginal_nonneg _ _,marginal_total _ fair_stationary _⟩
      change blockInfo 0 fairLaw n ≤ _ at h
      simpa only [identity_fair_info] using h
  simp [capacity,eq,show ∀ n : ℕ,(n:ℝ)+1≠0 by intro n;positivity]

theorem delete_all_rate (P : Family) (hP : Stationary P) : rate 1 P=0 := by
  simp [rate,blockInfo,erasure_info _ (marginal_total _ hP _)]

theorem delete_all_capacity : capacity 1=0 := by
  have eq (n : ℕ) : blockCapacity 1 n=0 := by
    obtain ⟨p,hp,_⟩ := block_optimum 1 n
    simpa [hp] using erasure_info p.val p.property.2
  simp [capacity,eq]

end
end BDC.Endpoints
