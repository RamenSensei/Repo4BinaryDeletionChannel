import BDC.Edits

/-! The sharp TIT VI.B cost for the actual reference-buffer kernel.
Split a word into staying and moving mass. On the reference side, reserve
1/(1+a) of every target atom for stays, with a=θ pJ/pK. The comparison
of arrival odds guarantees that the resulting reference output is at most q.
Forgetting the move flag then contracts relative entropy. -/
namespace BDC.SharpEdit
open BDC.EditCost Finset Real
open scoped BigOperators
noncomputable section

private theorem scale_term {x y a b : ℝ} (hy : 0<y) (ha : 0<a) (hb : 0<b) :
    (a*x)*(log (a*x)-log (b*y))=a*(x*(log x-log y))+(a*x)*(log a-log b) := by
  by_cases z : x=0
  · simp [z]
  rw [Real.log_mul ha.ne' z,Real.log_mul hb.ne' hy.ne'];ring

private theorem edit_push {X : Type*} [Fintype X] [DecidableEq X] (p : X→ℝ)
    (J : Finset X) (θ : ℝ) (U : X→X→ℝ) (y : X) :
    push p (editKernel J θ U) y=p y*stay J θ y+θ*∑x∈J,p x*U x y := by
  simp only [push,editKernel,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  congr 1
  rw [Finset.mul_sum,←Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact Finset.sum_congr rfl fun _ _=>by ring

private theorem one {X : Type*} [Fintype X] [DecidableEq X]
    (p q : X→ℝ) (J K : Finset X) (disj : Disjoint J K) (U : X→X→ℝ)
    {θ ε R j k : ℝ} (hp : ∀ x,0≤p x) (hq : ∀ x,0<q x) (ht : 0<θ) (te : θ≤ε)
    (e1 : ε<1) (rpos : 0<R) (jp : 0<j) (kp : 0<k) (cap : θ*j≤ε*k)
    (jlaw : ∑ x∈J,p x=j) (klaw : ∑ x∈K,p x=k) (un : ∀ x y,0≤U x y)
    (uo : ∀ x∈J,∑ y,U x y=1) (us : ∀ x∈J,∀ y,y∉K → U x y=0)
    (arrive : ∀ y∈K,∑ x∈J,q x*U x y≤(R*j/k)*q y) :
    kl (push p (editKernel J θ U)) q ≤ kl p q+(log R+log ((1+ε)/(1-ε)))*θ*j := by
  classical
  let w:=1+θ*j/k
  have t1 : 0<1-θ := by linarith
  have wp : 0<w := by dsimp [w];positivity
  have wr : 0<w*R := mul_pos wp rpos
  have mpos : 0<θ/(w*R) := div_pos ht wr
  let T : X⊕J → X→ℝ := Sum.elim (fun x y=>if y=x then 1 else 0) (fun x y=>U x.val y)
  let sr (x : X) := if x∈K then w⁻¹ else 1
  let ps : X⊕J → ℝ := Sum.elim (fun x=>stay J θ x * p x) (fun x=>θ*p x.val)
  let qs : X⊕J → ℝ := Sum.elim (fun x=>sr x*q x) (fun x=>θ/(w*R)*q x.val)
  have stp x : 0<stay J θ x := by unfold stay;split <;> positivity
  have srp x : 0<sr x := by dsimp [sr];split <;> positivity
  have psn : ∀ x,0≤ps x := by rintro (x|x);exact mul_nonneg (stp _).le (hp _);exact mul_nonneg ht.le (hp _)
  have qsp : ∀ x,0<qs x := by rintro (x|x);exact mul_pos (srp _) (hq _);exact mul_pos mpos (hq _)
  have tn : ∀ x y,0≤T x y := by
    rintro (x|x) y
    · change 0 ≤ (if y=x then (1:ℝ) else 0);split <;> norm_num
    · exact un _ _
  have normalized : ∀ x,∑ y,T x y=1 := by
    rintro (x|x)
    · simp [T]
    · exact uo _ x.property
  have splitout (f g : X→ℝ) (y : X) :
      push (Sum.elim f (fun x : J=>g x.val)) T y = f y + ∑ x∈J,g x*U x y := by
    unfold push
    simp only [Fintype.sum_sum_type,T,Sum.elim_inl,Sum.elim_inr,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [Finset.sum_coe_sort J (fun x=>g x*U x y)]
  have pshape : push ps T=push p (editKernel J θ U) := by
    funext y
    rw [edit_push,show push ps T y=_ from splitout (fun x=>stay J θ x*p x) (fun x=>θ*p x) y]
    simp only [mul_assoc,←Finset.mul_sum];rw [mul_comm (stay J θ y)]
  have qshape (y) : push qs T y=sr y*q y+θ/(w*R)*∑ x∈J,q x*U x y := by
    rw [show push qs T y=_ from splitout (fun x=>sr x*q x) (fun x=>θ/(w*R)*q x) y]
    simp only [mul_assoc,Finset.mul_sum]
  have qout (y) : 0<push qs T y := by
    rw [qshape]
    exact add_pos_of_pos_of_nonneg (mul_pos (srp _) (hq _)) (mul_nonneg mpos.le (sum_nonneg fun x _=>mul_nonneg (hq x).le (un ..)))
  have dom (y) : push qs T y≤q y := by
    rw [qshape]
    by_cases h : y∈K
    · simp only [sr,h,if_true]
      calc _ ≤ w⁻¹*q y+θ/(w*R)*((R*j/k)*q y) := add_le_add le_rfl (mul_le_mul_of_nonneg_left (arrive y h) mpos.le)
           _ = q y := by field_simp [wp.ne',rpos.ne',kp.ne'];dsimp [w];field_simp
    · simp only [sr,h,if_false,one_mul]
      simp [Finset.sum_eq_zero (s:=J) (f:=fun x=>q x*U x y) (fun x hx=>by rw [us x hx y h,mul_zero])]
  have dpi := finite_data_processing ps qs T psn qsp tn normalized qout
  have dec : kl (push ps T) q ≤ kl (push ps T) (push qs T) := by
    apply Finset.sum_le_sum;intro y _
    have nonneg : 0≤push ps T y := sum_nonneg fun x _=>mul_nonneg (psn x) (tn x y)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (log_le_log (qout y) (dom y)) _) nonneg
  have node (x : X) :
      (stay J θ x*p x)*(log (stay J θ x*p x)-log (sr x*q x))+
        (if x∈J then (θ*p x)*(log (θ*p x)-log ((θ/(w*R))*q x)) else 0) =
      p x*(log (p x)-log (q x))+
        (if x∈J then p x*((1-θ)*log (1-θ)+θ*log (w*R)) else 0)+
        (if x∈K then p x*log w else 0) := by
    rw [scale_term (hq x) (stp x) (srp x),scale_term (hq x) ht mpos]
    by_cases jx : x∈J
    · have kx : x∉K := fun h=>disjoint_left.mp disj jx h
      simp only [stay,sr,jx,kx,if_true,if_false,Real.log_one,sub_zero,add_zero,Real.log_div ht.ne' wr.ne']
      ring
    · by_cases kx : x∈K <;> simp [stay,sr,jx,kx,Real.log_inv]
  have splitkl : kl ps qs=kl p q + j*((1-θ)*log (1-θ)+θ*log (w*R))+k*log w := by
    unfold kl;rw [Fintype.sum_sum_type]
    simp only [ps,qs,Sum.elim_inl,Sum.elim_inr]
    rw [Finset.sum_coe_sort J (fun x=>(θ*p x)*(log (θ*p x)-log ((θ/(w*R))*q x)))]
    have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>node x)
    simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,←Finset.sum_mul,jlaw,klaw] at eq
    exact eq
  have wlog : k*log w≤θ*j := by
    have le := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos wp) kp.le
    have calcW : k*(w-1)=θ*j := by dsimp [w];field_simp;ring
    exact le.trans_eq calcW
  have old := Real.log_le_sub_one_of_pos t1
  have old' := mul_le_mul_of_nonneg_left old (mul_nonneg jp.le t1.le)
  have wt : w≤1+ε := by dsimp [w];exact add_le_add_right ((div_le_iff₀ kp).mpr cap) _
  have wu := log_le_log wp wt
  have loss : θ≤ -log (1-ε) := by linarith [Real.log_le_sub_one_of_pos (show 0<1-ε by linarith)]
  rw [←pshape]
  refine (dec.trans dpi).trans ?_
  rw [splitkl,Real.log_mul wp.ne' rpos.ne',Real.log_div (by linarith : 1+ε≠0) (by linarith : 1-ε≠0)]
  have a := mul_le_mul_of_nonneg_left wu (mul_nonneg ht.le jp.le)
  have b := mul_le_mul_of_nonneg_left loss (mul_nonneg ht.le jp.le)
  nlinarith only [old',wlog,a,b]

/-- One step, using any valid upper bound on the reference odds distortion.
In bits its constant is log₂ R + log₂ ((1+ε)/(1−ε)). -/
theorem buffered_odds {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]
    (p q : X→ℝ) (J K : Finset X) (disj : Disjoint J K) (ext : X→E)
    {θ ε R j k : ℝ} (hp : ∀ x,0≤p x) (hq : ∀ x,0<q x) (ht : 0<θ) (te : θ≤ε)
    (e1 : ε<1) (rpos : 0<R) (jp : 0<j) (kp : 0<k) (cap : θ*j≤ε*k)
    (jlaw : ∑ x∈J,p x=j) (klaw : ∑ x∈K,p x=k)
    (possible : ∀ x∈J,0<fiberMass q K ext (ext x))
    (odds : ∀ e,fiberMass q J ext e ≤ (R*j/k)*fiberMass q K ext e) :
    kl (push p (editKernel J θ (buffers q K ext))) q ≤ kl p q+(log R+log ((1+ε)/(1-ε)))*θ*j := by
  refine one p q J K disj _ hp hq ht te e1 rpos jp kp cap jlaw klaw (buffers_nonneg q hq K ext) ?_ ?_ ?_
  · intro x hx
    rw [←buffers_one q K ext x (possible x hx)]
    exact (sum_subset (subset_univ K) (fun y _ hy=>by simp [buffers,hy])).symm
  · intro x _ y hy;simp [buffers,hy]
  · intro y hy
    have pos : 0<fiberMass q K ext (ext y) := by
      apply lt_of_lt_of_le (hq y)
      have := Finset.single_le_sum (f:=fun i=>if ext i=ext y then q i else 0)
        (fun i (_ : i∈K)=>by split <;> first | exact (hq i).le | rfl) hy
      simpa [fiberMass] using this
    have arrival : ∑x∈J,q x*buffers q K ext x y=fiberMass q J ext (ext y)*(q y/fiberMass q K ext (ext y)) := by
      unfold fiberMass;rw [Finset.sum_mul];apply sum_congr rfl;intro x _
      by_cases h : ext x=ext y <;> simp [buffers,fiberMass,hy,h]
    rw [arrival]
    calc
      _ ≤ ((R*j/k)*fiberMass q K ext (ext y))*(q y/fiberMass q K ext (ext y)) :=
        mul_le_mul_of_nonneg_right (odds _) (div_nonneg (hq y).le pos.le)
      _ = _ := by field_simp

/-- Sharp one-cell estimate from the genuine two-sided buffered comparisons. -/
theorem buffered {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]
    (p q : X→ℝ) (J K : Finset X) (hd : Disjoint J K) (ext : X→E)
    {θ U ℓ ε : ℝ} (hp : ∀ x,0≤p x) (hq : ∀ x,0<q x) (ht : 0<θ) (te : θ≤ε)
    (e1 : ε<1) (hu : 0<U) (hl : 0<ℓ) (jp : 0<∑ x∈J,q x) (kp : 0<∑ x∈K,q x)
    (cap : θ*(∑ x∈J,q x)≤ε*(∑ x∈K,q x))
    (jlaw : ∑ x∈J,p x=∑ x∈J,q x) (klaw : ∑ x∈K,p x=∑ x∈K,q x)
    (upper : ∀ e,fiberMass q J ext e≤U*(∑ x∈J,q x)*fiberMass q univ ext e)
    (lower : ∀ e,ℓ*(∑ x∈K,q x)*fiberMass q univ ext e≤fiberMass q K ext e) :
    kl (push p (editKernel J θ (buffers q K ext))) q ≤ kl p q+
      (log (U/ℓ)+log ((1+ε)/(1-ε)))*θ*∑x∈J,q x := by
  let j:=∑x∈J,q x
  let k:=∑x∈K,q x
  apply buffered_odds p q J K hd ext hp hq ht te e1 (div_pos hu hl) jp kp cap jlaw klaw
  · intro x _
    exact lt_of_lt_of_le (mul_pos (mul_pos hl kp) (total_fiber_pos q hq ext x)) (lower _)
  · intro e
    calc
      _ ≤ U*j*fiberMass q univ ext e := upper e
      _ = (U/ℓ*j/k)*(ℓ*k*fiberMass q univ ext e) := by field_simp [hl.ne',show k≠0 from kp.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (lower e) (div_nonneg (mul_nonneg (div_nonneg hu.le hl.le) jp.le) kp.le)

end
end BDC.SharpEdit
