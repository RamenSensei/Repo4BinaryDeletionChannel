import BDC.PhaseEventMixing
import BDC.BlockModel
import Mathlib.Topology.Instances.Matrix

/-! On a finite block alphabet, entrywise exponential independence of ordinary
word pairs determines the rank-one limit of the actual total matrix. -/
namespace BDC.BlockProjection
open Matrix Submodule Set Filter BDC.Information
open scoped BigOperators Topology
noncomputable section

variable {p r : ℕ} {m : BWord p→ℝ}
def Model.total (M : Model p r m) := ∑ b,M.A b
def Model.projection (M : Model p r m) := vecMulVec M.β M.α

def joint (m : BWord p→ℝ) (j : ℕ) (u v : BWord p) := ∑ z : Fin j→Raw p,m (u++List.ofFn z++v)

private theorem word_power (M : Model p r m) (j : ℕ) :
    M.total^j=∑ z : Fin j→Raw p,prodWord M.A (List.ofFn z) := by
  induction j with
  | zero => simp [prodWord]
  | succ j ih =>
    let e := Fin.consEquiv (fun _ : Fin (j+1) => Raw p)
    rw [pow_succ',ih,Model.total,Finset.sum_mul,←e.sum_comp,Fintype.sum_prod_type]
    simp [e,Fin.consEquiv_apply,List.ofFn_succ,prodWord,Finset.mul_sum]

private def geometricZero (ρ : ℝ) : Submodule ℝ (ℕ→ℝ) where
  carrier := {f | ∃ C : ℝ, 0≤C ∧ ∀ j, |f j|≤C*ρ^j}
  zero_mem' := ⟨0,le_rfl,by simp⟩
  add_mem' := by
    rintro f g ⟨A,nn,hh⟩ ⟨B,nn',hh'⟩
    exact ⟨A+B,add_nonneg nn nn',fun j => (abs_add_le ..).trans ((add_le_add (hh j) (hh' j)).trans_eq (add_mul ..).symm)⟩
  smul_mem' := by
    rintro a f ⟨B,nn,h⟩
    exact ⟨|a| * B,mul_nonneg (abs_nonneg _) nn,fun j=>by
      simpa only [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc] using mul_le_mul_of_nonneg_left (h j) (abs_nonneg a)⟩

/-- The exponentially small word defects determine all entries, including
their limits, in any reachable and observable real coordinates. -/
theorem geometric (M : Model p r m) {ρ : ℝ} (hn : 0≤ρ)
    (mix : ∀ u v, ∃ D : ℝ, 0≤D ∧ ∀ j, |joint m j u v-m u*m v|≤D*ρ^j) :
    ∃ C : ℝ, 0≤C ∧ ∀ (j : ℕ) (a b : Fin r), |(M.total^j) a b-M.β a*M.α b|≤C*ρ^j := by
  let row (u : BWord p) := vecMul M.α (prodWord M.A u)
  have rows : span ℝ (range row)=⊤ := by
    apply (span_flip_eq_top_iff_linearIndependent (f:=Function.swap row)).mpr
    apply Fintype.linearIndependent_iff.mpr
    intro f h i
    have z := M.see f fun w => by
      rw [dotProduct_mulVec]
      simpa only [dotProduct,row,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.swap,Pi.zero_apply,mul_comm] using congrFun h w
    exact congrFun z i
  let sand (a b : Fin r→ℝ) (j : ℕ) := dotProduct a ((M.total^j-M.projection).mulVec b)
  have base (u v : BWord p) : sand (row u) ((prodWord M.A v).mulVec M.β)∈geometricZero ρ := by
    obtain ⟨D,nn,h⟩ := mix u v
    refine ⟨D,nn,fun j=>?_⟩
    have corr : joint m j u v=dotProduct (row u) ((M.total^j).mulVec ((prodWord M.A v).mulVec M.β)) := by
      simp only [joint,word_power,sum_mulVec,dotProduct_sum]
      apply Finset.sum_congr rfl;intro z _
      rw [M.repr];simp only [prodWord,List.map_append,List.prod_append,row,←dotProduct_mulVec,Matrix.mulVec_mulVec]
      rw [Matrix.mul_assoc]
    have prod : dotProduct (row u) (M.projection.mulVec ((prodWord M.A v).mulVec M.β))=m u*m v := by
      rw [Model.projection,vecMulVec_mulVec,dotProduct_smul]
      rw [op_smul_eq_mul]
      dsimp only [row]
      rw [←dotProduct_mulVec,←M.repr,←M.repr]
    simpa only [sand,sub_mulVec,dotProduct_sub,prod,←corr] using h j
  have right (u : BWord p) (b : Fin r→ℝ) : sand (row u) b∈geometricZero ρ := by
    have hb : b∈span ℝ (range (fun v => (prodWord M.A v).mulVec M.β)) := M.reach ▸ mem_top
    induction hb using Submodule.span_induction with
    | mem y hy => obtain ⟨v,rfl⟩:=hy;exact base u v
    | zero => simp only [sand,mulVec_zero,dotProduct_zero];exact (geometricZero ρ).zero_mem
    | add f g hf hg iv iw => simp only [sand,mulVec_add,dotProduct_add];exact (geometricZero ρ).add_mem iv iw
    | smul a f hf iv => simp only [sand,mulVec_smul,dotProduct_smul];exact (geometricZero ρ).smul_mem a iv
  have all (a b : Fin r→ℝ) : sand a b∈geometricZero ρ := by
    have ha : a∈span ℝ (range row) := rows ▸ mem_top
    induction ha using Submodule.span_induction with
    | mem y hy => obtain ⟨u,rfl⟩:=hy;exact right u b
    | zero => simp only [sand,zero_dotProduct];exact (geometricZero ρ).zero_mem
    | add f g hf hg iv iw => simp only [sand,add_dotProduct];exact (geometricZero ρ).add_mem iv iw
    | smul c f hf iv => simp only [sand,smul_dotProduct];exact (geometricZero ρ).smul_mem c iv
  have entries (i k : Fin r) : ∃ C : ℝ,0≤C ∧ ∀ j : ℕ, |(M.total^j) i k-M.β i*M.α k|≤C*ρ^j := by
    obtain ⟨C,nn,h⟩:=all (Pi.single i 1) (Pi.single k 1)
    exact ⟨C,nn,fun j=>by simpa [sand,Model.projection,vecMulVec_apply,mulVec_single_one,single_dotProduct] using h j⟩
  choose C nn bd using entries
  refine ⟨∑ i,∑ k,C i k,Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun k _=>nn i k)),fun j i k=>?_⟩
  have hi : ∑ l,C i l ≤ ∑ a,∑ l,C a l := Finset.single_le_sum (s:=Finset.univ) (fun a _=>Finset.sum_nonneg (fun l _=>nn a l)) (Finset.mem_univ i)
  have hk := Finset.single_le_sum (s:=Finset.univ) (fun l _=>nn i l) (Finset.mem_univ k)
  exact (bd i k j).trans (mul_le_mul_of_nonneg_right (hk.trans hi) (pow_nonneg hn _))

/-- A rank-one projection onto precisely the fixed vectors, commuting with
the total matrix. -/
structure Conclusion (M : Model p r m) (ρ : ℝ) : Prop where
  bound : ∃ C : ℝ, 0≤C ∧ ∀ (j : ℕ) (a b : Fin r), |(M.total^j) a b-M.β a*M.α b|≤C*ρ^j
  limit : Tendsto (fun j : ℕ => M.total^j) atTop (𝓝 M.projection)
  idempotent : M.projection*M.projection=M.projection
  left : M.total*M.projection=M.projection
  right : M.projection*M.total=M.projection
  fixed (x : Fin r→ℝ) : M.total.mulVec x=x ↔ M.projection.mulVec x=x

set_option maxHeartbeats 800000 in
theorem conclusion (M : Model p r m) {ρ : ℝ} (nn : 0≤ρ) (small : ρ<1)
    (mix : ∀ u v, ∃ D : ℝ, 0≤D ∧ ∀ j, |joint m j u v-m u*m v|≤D*ρ^j) : Conclusion M ρ := by
  obtain ⟨C,nnC,h⟩ := geometric M nn mix
  have lim : Tendsto (fun j : ℕ=>M.total^j) atTop (𝓝 M.projection) := by
    apply tendsto_pi_nhds.mpr;intro i;apply tendsto_pi_nhds.mpr;intro k
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq,Model.projection,vecMulVec_apply] using squeeze_zero (fun j=>abs_nonneg _) (fun j=>h j i k)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one nn small).const_mul C)
  have plus := (tendsto_add_atTop_iff_nat 1).2 lim
  have left : M.total*M.projection=M.projection := tendsto_nhds_unique (lim.const_mul M.total) (by simpa only [pow_succ'] using plus)
  have invariant (j : ℕ) : M.total^j*M.projection=M.projection := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,Matrix.mul_assoc,left,ih]
  have idem : M.projection*M.projection=M.projection := tendsto_nhds_unique (lim.mul_const M.projection)
    (by simpa only [invariant] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>M.projection) atTop (𝓝 M.projection)))
  refine ⟨⟨C,nnC,h⟩,lim,idem,
    left,tendsto_nhds_unique (lim.mul_const M.total) (by simpa only [pow_succ] using plus),fun x => ⟨?_,?_⟩⟩
  · intro hx
    have eq (j : ℕ) : (M.total^j).mulVec x=x := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ',←Matrix.mulVec_mulVec,ih,hx]
    have cont : Continuous (fun t : Matrix (Fin r) (Fin r) ℝ=>t.mulVec x) := by
      unfold Matrix.mulVec dotProduct;fun_prop
    have eqLim : Tendsto (fun j : ℕ=>(M.total^j).mulVec x) atTop (𝓝 x) := by
      simpa only [eq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>x) atTop (𝓝 x))
    exact tendsto_nhds_unique (cont.continuousAt.tendsto.comp lim) eqLim
  · intro hx;calc
      _ = M.total.mulVec (M.projection.mulVec x) := congrArg _ hx.symm
      _ = _ := by rw [Matrix.mulVec_mulVec,left,hx]

end
end BDC.BlockProjection
