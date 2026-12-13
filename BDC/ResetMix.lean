import BDC.Reset

namespace BDC.Reset
open BDC.Cylinders BDC.Source BDC.ShiftAverage Filter
open scoped Topology
noncomputable section

def bound (p : W) (K : ℝ) (f : W) := ∀ u v, f (u++v)≤K*f u*p v
private theorem state_bound (p : W) (θ K : ℝ) (bp : bound p K p) (h0 : 0≤θ) (h1 : θ≤1)
    {f : W} (nn : 0≤f) (bf : bound p K f) (pn : 0≤p) (u : Word) :
    0≤state p θ f u ∧ bound p K (state p θ f u) := by
  induction u generalizing f with
  | nil => exact ⟨nn,bf⟩
  | cons b u ih =>
    apply ih
    · intro w;exact add_nonneg (mul_nonneg (by linarith) (nn _)) (mul_nonneg (mul_nonneg h0 (nn _)) (pn _))
    · intro a v;unfold step
      have l := mul_le_mul_of_nonneg_left (bf (b::a) v) (sub_nonneg.mpr h1)
      have r := mul_le_mul_of_nonneg_left (bp (b::a) v) (mul_nonneg h0 (nn []))
      simp only [List.cons_append] at *;linarith

private theorem state_right (p : W) (θ : ℝ) (hp : RightLaw p) {f : W} (hf : RightLaw f) (w : Word) :
    RightLaw (state p θ f w) := by
  induction w generalizing f with
  | nil => exact hf
  | cons b w ih => exact ih (step_right _ _ hp hf b)

def unseen (p : W) (θ : ℝ) (f : W) : ℕ → W
  | 0 => f
  | n+1 => unseen p θ (step p θ false f+step p θ true f) n

private theorem sum_gap (p : W) (θ : ℝ) (f : W) (v : Word) (n : ℕ) :
    (∑ z : Fin n→Bool, read p θ f (List.ofFn z++v)) = read p θ (unseen p θ f n) v := by
  induction n generalizing f with
  | zero => simp [unseen]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1)=>Bool)
    rw [←e.sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [e,Fin.consEquiv_apply,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.cons_append]
    rw [unseen,←ih (step p θ false f + step p θ true f)]
    simp only [read_add,Finset.sum_add_distrib]
    apply add_comm

private theorem shift_right {f : W} (h : RightLaw f) : RightLaw (shiftOp f) := by
  intro w;simp only [shift_apply];rw [h (false::w),h (true::w)];simp only [List.cons_append];ring

private theorem projected (P : Family) (hP : Stationary P) (θ : ℝ) {f : W} (hf : RightLaw f) (n : ℕ) :
    unseen (mass P) θ f n = (1-θ)^n • shiftBy n f + ((1-(1-θ)^n)*f []) • mass P := by
  let p:=mass P
  have inv : shiftOp p=p := funext (fun w => (hP.2.1 w).symm)
  have byInv (j) : shiftBy j p=p := by
    induction j with
    | zero => rfl
    | succ j ih => change shiftOp (shiftBy j p)=p;rw [ih,inv]
  induction n generalizing f with
  | zero => simp [unseen,shiftBy]
  | succ n ih =>
    let g := step p θ false f+step p θ true f
    have gg : g = (1-θ) • shiftOp f + (θ*f []) • p := by
      funext w
      change step p θ false f w+step p θ true f w=(1-θ)*shiftOp f w+(θ*f [])*p w
      simp only [step,shift_apply];have eq := hP.2.1 w;change p w=p (false::w)+p (true::w) at eq; rw [eq];ring
    have g0 : g []=f [] := by
      rw [gg];change (1-θ)*(f [false]+f [true])+θ*f []*mass P []=f []
      rw [hP.1];have eq:=hf [];simp only [List.nil_append] at eq;rw [←eq];ring
    have right : RightLaw g := fun w => by
      change step p θ false f w + step p θ true f w = _
      rw [step_right _ _ hP.2.2 hf false w,step_right _ _ hP.2.2 hf true w]
      dsimp [g];ring
    have comm (j) : shiftBy j (shiftOp f)=shiftBy (j+1) f := by
      induction j with
      | zero => rfl
      | succ j ih => exact congrArg shiftOp ih
    change unseen p θ g n=_
    rw [ih right,g0,gg,map_add,map_smul,map_smul,byInv,comm]
    funext w;simp [pow_succ];ring

theorem psi (P : Family) (hP : Stationary P) {θ : ℝ} (h0 : 0<θ) (h1 : θ<1)
    {s : ℕ} (rank : MinorsVanish s P) : PsiMixing (family θ P hP h0.le h1.le) := by
  let p:=mass P
  let Q:=family θ P hP h0.le h1.le
  obtain ⟨K,hK,bp⟩:=finite_rank_product_upper P hP s rank
  have pn : 0≤p := fun w=>(P w).property.1
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h1.le) (show 1-θ<1 by linarith)).mul_const K
  rw [zero_mul] at H
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (H.eventually_lt_const he)
  refine ⟨N,fun j hj u v=>?_⟩
  let f:=state p θ p u
  have f0 : f []=mass Q u := rfl
  have fr : RightLaw f := state_right p θ hP.2.2 hP.2.2 u
  obtain ⟨fn,fb⟩:=state_bound p θ K bp h0.le h1.le pn bp pn u
  have sb (j : ℕ) : 0≤shiftBy j f ∧ bound p K (shiftBy j f) ∧ RightLaw (shiftBy j f) ∧ shiftBy j f []=f [] := by
    induction j with
    | zero => exact ⟨fn,fb,fr,rfl⟩
    | succ j ih =>
      let a := shiftBy j f
      change 0≤shiftOp a ∧ bound p K (shiftOp a) ∧ RightLaw (shiftOp a) ∧ shiftOp a []=f []
      refine ⟨fun w=>add_nonneg (ih.1 _) (ih.1 _),?_,shift_right ih.2.2.1,?_⟩
      · intro l t;have x:=ih.2.1 (false::l) t;have y:=ih.2.1 (true::l) t
        change a (false::(l++t))+a (true::(l++t)) ≤ K*(a (false::l)+a (true::l))*p t
        simp only [List.cons_append] at x y;change a _ ≤ _ at x y;linarith
      · exact (ih.2.2.1 []).symm.trans ih.2.2.2
  have upper : shiftBy j f ≤ (K*f []) • p := fun w=>by
    simpa only [List.nil_append,(sb j).2.2.2,Pi.smul_apply,smul_eq_mul] using (sb j).2.1 [] w
  have lo := read_nn p θ (sb j).1 pn h0.le h1.le v
  have up := read_mono p θ upper pn h0.le h1.le v
  rw [read_smul] at up
  have joint' : joint Q j u v = read p θ (unseen p θ f j) v := by
    rw [←sum_gap];apply Finset.sum_congr rfl;intro z _
    change state p θ p ((u++List.ofFn z)++v) []=_
    rw [List.append_assoc,state_append];rfl
  rw [joint',projected P hP θ fr,read_add,read_smul,read_smul]
  change (1-ε)*f []*read p θ p v ≤ _ ∧ _ ≤ (1+ε)*f []*read p θ p v
  let a := (1-θ)^j
  have a0 : 0≤a := pow_nonneg (sub_nonneg.mpr h1.le) _
  have small : a*K<ε := hN j hj
  have ae : a≤ε := by nlinarith
  have V := read_nn p θ pn pn h0.le h1.le v
  have uv := mul_nonneg (fn []) V
  have l := mul_le_mul_of_nonneg_right ae uv
  have r := mul_le_mul_of_nonneg_right small.le uv
  have upper' := mul_le_mul_of_nonneg_left up a0
  have lower' := mul_nonneg a0 lo
  change _ ≤ a*_+((1-a)*f [])*_ ∧ _ ≤ _
  constructor <;> nlinarith [mul_nonneg a0 uv]

end
end BDC.Reset
