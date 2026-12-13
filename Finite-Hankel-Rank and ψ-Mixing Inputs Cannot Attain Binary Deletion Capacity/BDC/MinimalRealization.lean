import BDC.HiddenMarkov
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The canonical signed real realization has exactly the word-Hankel rank. -/
namespace BDC.MinimalRealization
open BDC.Cylinders Matrix Submodule Set BDC.HiddenMarkov
open scoped BigOperators
noncomputable section

abbrev States (P : Family) := span ℝ (range (hankelMatrix P).col)

private def column (P : Family) (v : Word) : States P :=
  ⟨(hankelMatrix P).col v,subset_span ⟨v,rfl⟩⟩

private def shiftEnd (u : Word) : (Word → ℝ) →ₗ[ℝ] (Word → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun t => t++u)

private theorem invariant (P : Family) (u : Word) (f : Word → ℝ) (hf : f∈States P) :
    shiftEnd u f ∈ States P := by
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v,rfl⟩ := hy
    apply subset_span
    refine ⟨u++v,?_⟩
    funext w
    change mass P (w++(u++v))=mass P ((w++u)++v)
    rw [List.append_assoc]
  | zero => simp
  | add v w hv hw iv iw => rw [map_add]; exact add_mem iv iw
  | smul a v hv iv => rw [map_smul];exact smul_mem _ _ iv

private def advance (P : Family) (u : Word) : States P →ₗ[ℝ] States P :=
  ((shiftEnd u).comp (States P).subtype).codRestrict (States P) (fun f => invariant P u f f.2)

/-- The state-space dimension is exactly the finite real rank. The two span
tests at the end assert reachability and observability in these coordinates. -/
theorem exists_minimal (P : Family) (s : ℕ) (rk : (hankelMatrix P).cRank=s) :
    ∃ (α β : Fin s → ℝ) (A : Bool → Matrix (Fin s) (Fin s) ℝ),
      (∀ w, mass P w=dotProduct α ((matrixWord A w).mulVec β)) ∧
      span ℝ (range (fun v => (matrixWord A v).mulVec β))=⊤ ∧
      (∀ f, (∀ u, dotProduct α ((matrixWord A u).mulVec f)=0) → f=0) ∧
      (Stationary P → dotProduct α β=1 ∧ vecMul α (A false+A true)=α ∧ (A false+A true).mulVec β=β) := by
  let : Module.Finite ℝ (States P) := Module.finite_of_rank_eq_nat rk
  let e := Module.finBasisOfFinrankEq ℝ (States P) (Module.finrank_eq_of_rank_eq rk)
  let α : Fin s → ℝ := fun i => (e i).val []
  let β : Fin s → ℝ := e.repr (column P [])
  let A (b : Bool) := LinearMap.toMatrix e e (advance P [b])
  have eval (f : States P) : dotProduct α (e.repr f)=f.val [] := by
    have E := congrArg (fun z : States P => z.val []) (e.sum_repr f)
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at E
    simpa only [dotProduct,α,mul_comm] using E
  have act (u : Word) (f : States P) :
      (matrixWord A u).mulVec (e.repr f) = e.repr (advance P u f) := by
    induction u with
    | nil =>
      rw [matrixWord,one_mulVec]
      have eq : advance P [] f=f := by ext w;change f.val (w++[])=f.val w;simp
      rw [eq]
    | cons b u ih =>
      rw [matrixWord,←Matrix.mulVec_mulVec,ih]
      rw [show (A b).mulVec (e.repr (advance P u f))=e.repr (advance P [b] (advance P u f)) from
        LinearMap.toMatrix_mulVec_repr ..]
      congr 2
      ext w
      change f.val ((w++[b])++u)=f.val (w++b::u)
      simp
  have reach (u : Word) : (matrixWord A u).mulVec β = e.repr (column P u) := by
    rw [show β=(e.repr (column P []) : Fin s → ℝ) by rfl,act]
    congr 2
    ext w
    change mass P ((w++u)++[])=mass P (w++u)
    simp
  have obs (u : Word) (f : States P) : dotProduct α ((matrixWord A u).mulVec (e.repr f))=f.val u := by
    rw [act,eval];rfl
  refine ⟨α,β,A,fun w => ?_,?_,?_,?_⟩
  · rw [reach,eval];rfl
  · apply top_unique
    intro x _
    obtain ⟨f,rfl⟩ := e.equivFun.surjective x
    have in_span (g : Word→ℝ) (hg : g∈States P) :
        e.equivFun ⟨g,hg⟩ ∈ span ℝ (range fun v => (matrixWord A v).mulVec β) := by
      induction hg using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨w,rfl⟩ := hv
        exact subset_span ⟨w,reach w⟩
      | zero => exact (map_zero e.equivFun ▸ zero_mem _) 
      | add v w hv hw iv iw =>
        change e.equivFun (⟨v,hv⟩+⟨w,hw⟩)∈_
        rw [map_add]; exact add_mem iv iw
      | smul c v hv iv =>
        change e.equivFun (c • ⟨v,hv⟩)∈_
        rw [map_smul];exact smul_mem _ _ iv
    exact in_span f.val f.2
  · intro x tests
    obtain ⟨f,rfl⟩ := e.equivFun.surjective x
    have eq : f=0 := by
      ext w
      exact (obs w f).symm.trans (tests w)
    rw [eq,map_zero]
  · intro hp
    refine ⟨(eval (column P [])).trans hp.1,?_,?_⟩
    · have sum (g : Word→ℝ) (hg : g∈States P) : g [false]+g [true]=g [] := by
        induction hg using Submodule.span_induction with
        | mem v hv => obtain ⟨w,rfl⟩ := hv; exact (hp.2.1 w).symm
        | zero => simp
        | add v w hv hw iv iw => simp only [Pi.add_apply]; linarith
        | smul c v hv iv => simp only [Pi.smul_apply,smul_eq_mul]; rw [←mul_add,iv]
      funext i
      simp only [Matrix.vecMul,Matrix.add_apply,dotProduct,mul_add,Finset.sum_add_distrib]
      have FA (b : Bool) : ∑ j, α j*A b j i = (e i).val [b] := by
        simp only [A,LinearMap.toMatrix_apply]
        exact (eval (advance P [b] (e i)))
      rw [FA,FA];exact sum _ (e i).2
    · rw [Matrix.add_mulVec]
      have letter (b : Bool) : (A b).mulVec β = e.equivFun (column P [b]) := by
        simpa [matrixWord] using reach [b]
      rw [letter,letter,←map_add]
      have eq : column P [false]+column P [true]=column P [] := by
        ext w
        change mass P (w++[false])+mass P (w++[true])=mass P (w++[])
        simpa using (hp.2.2 w).symm
      rw [eq];rfl

private def envelope (P : Family) : Submodule ℝ (Word → ℝ) where
  carrier := {f | ∃ C : ℝ, 0≤C ∧ ∀ w, |f w| ≤ C*mass P w}
  zero_mem' := ⟨0,le_rfl,by simp⟩
  add_mem' := by
    rintro f g ⟨a,ha,af⟩ ⟨b,hb,bg⟩
    refine ⟨a+b,add_nonneg ha hb,fun w => ?_⟩
    exact (abs_add_le ..).trans ((add_le_add (af w) (bg w)).trans_eq (add_mul ..).symm)
  smul_mem' := by
    rintro c f ⟨a,ha,af⟩
    refine ⟨|c| * a,mul_nonneg (abs_nonneg _) ha,fun w => ?_⟩
    change |c*f w|≤_
    rw [abs_mul,mul_assoc];exact mul_le_mul_of_nonneg_left (af w) (abs_nonneg _)

/-- Uniform entrywise word and matrix-power bounds for every minimal
realization, with the original cylinder mass in the word bound. -/
theorem power_bounded {P : Family} (hp : Stationary P) {s : ℕ} (α β : Fin s→ℝ)
    (A : Bool → Matrix (Fin s) (Fin s) ℝ)
    (repr : ∀ w, mass P w=dotProduct α ((matrixWord A w).mulVec β))
    (reach : span ℝ (range (fun v => (matrixWord A v).mulVec β))=⊤)
    (see : ∀ f, (∀ u, dotProduct α ((matrixWord A u).mulVec f)=0) → f=0) :
    ∃ B : ℝ, 0≤B ∧ (∀ w i j, |matrixWord A w i j|≤B*mass P w) ∧
      ∀ n : ℕ, ∀ i j, |((A false+A true)^n) i j|≤B := by
  let r (u : Word) := vecMul α (matrixWord A u)
  have rows : span ℝ (range r)=⊤ := by
    apply (span_flip_eq_top_iff_linearIndependent (f:=Function.swap r)).mpr
    apply Fintype.linearIndependent_iff.mpr
    intro f h i
    have z := see f fun w => by
      rw [dotProduct_mulVec]
      simpa only [dotProduct,r,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.swap,Pi.zero_apply,mul_comm] using congrFun h w
    exact congrFun z i
  let sandwich (a b : Fin s→ℝ) (w : Word) := dotProduct a ((matrixWord A w).mulVec b)
  have base (u v : Word) : sandwich (r u) ((matrixWord A v).mulVec β)∈envelope P := by
    refine ⟨1,zero_le_one,fun w => ?_⟩
    change |dotProduct (vecMul α (matrixWord A u)) ((matrixWord A w).mulVec ((matrixWord A v).mulVec β))|≤_
    rw [←dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,←append,←append,←repr]
    rw [abs_of_nonneg (show 0≤mass P (u++w++v) from (P _).property.1),one_mul]
    exact (prefix_mass_le P hp _ _).trans (suffix_mass_le P hp _ _)
  have withRight (u : Word) (b : Fin s→ℝ) : sandwich (r u) b∈envelope P := by
    have hb : b∈span ℝ (range (fun v => (matrixWord A v).mulVec β)) := reach ▸ mem_top
    induction hb using Submodule.span_induction with
    | mem y hy => obtain ⟨v,rfl⟩ := hy; exact base u v
    | zero => simp only [sandwich,mulVec_zero,dotProduct_zero];exact (envelope P).zero_mem
    | add f g hf hg iv iw => simp only [sandwich,mulVec_add,dotProduct_add];exact (envelope P).add_mem iv iw
    | smul a f hf iv => simp only [sandwich,mulVec_smul,dotProduct_smul];exact (envelope P).smul_mem a iv
  have all (a b : Fin s→ℝ) : sandwich a b∈envelope P := by
    have ha : a∈span ℝ (range r) := rows ▸ mem_top
    induction ha using Submodule.span_induction with
    | mem y hy => obtain ⟨u,rfl⟩ := hy;exact withRight u b
    | zero => simp only [sandwich,zero_dotProduct];exact (envelope P).zero_mem
    | add f g hf hg iv iw => simp only [sandwich,add_dotProduct];exact (envelope P).add_mem iv iw
    | smul c f hf iv => simp only [sandwich,smul_dotProduct];exact (envelope P).smul_mem c iv
  have entries (i j : Fin s) : ∃ C : ℝ, 0≤C ∧ ∀ w, |matrixWord A w i j| ≤ C*mass P w := by
    obtain ⟨C,hC,H⟩ := all (Pi.single i 1) (Pi.single j 1)
    refine ⟨C,hC,fun w => ?_⟩
    simpa [sandwich,mulVec_single_one,single_dotProduct] using H w
  choose C nn bd using entries
  let B := ∑ i,∑ j,C i j
  have bound (w : Word) (i j : Fin s) : |matrixWord A w i j|≤B*mass P w := by
    have hi : ∑ l,C i l ≤ B := Finset.single_le_sum (s:=Finset.univ) (fun k _ => Finset.sum_nonneg (fun l _ => nn k l)) (Finset.mem_univ i)
    have hj := Finset.single_le_sum (s:=Finset.univ) (fun k _ => nn i k) (Finset.mem_univ j)
    exact (bd i j w).trans (mul_le_mul_of_nonneg_right (hj.trans hi) (P w).property.1)
  refine ⟨B,Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => nn i j)),bound,fun n i j => ?_⟩
  have pow (k : ℕ) : (A false+A true)^k=∑ b : BDC.Information.Raw k,matrixWord A (List.ofFn b) := by
    induction k with
    | zero => simp [matrixWord]
    | succ k ih =>
      let e := Fin.consEquiv (fun _ : Fin (k+1) => Bool)
      rw [pow_succ',ih,add_mul,←e.sum_comp,Fintype.sum_prod_type]
      simp [e,Fin.consEquiv_apply,List.ofFn_succ,matrixWord,Finset.mul_sum,add_comm]
  rw [pow,Matrix.sum_apply]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ u : BDC.Information.Raw n,B*mass P (List.ofFn u) := Finset.sum_le_sum (fun u _ => bound _ i j)
    _ = _ := by rw [←Finset.mul_sum];simpa [BDC.Source.marginal] using congrArg (B*·) (BDC.Source.marginal_total P hp n)

end
end BDC.MinimalRealization
