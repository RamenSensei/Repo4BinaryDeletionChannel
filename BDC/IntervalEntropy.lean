import BDC.RawGrid

/-! Entropy submodularity for consecutive deterministic input intervals.
Adding independent raw symbols outside either end can only increase the
conditional price of the hidden cut. -/
namespace BDC.IntervalEntropy
open BDC.Subadditivity BDC.RowSplit BDC.Channel BDC.Information BDC.RawGrid
open scoped BigOperators
noncomputable section
variable {X Y Z A B T : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype T]

private theorem info_entropy (p : X → ℝ) (K : X → Y → ℝ) :
    info p K = (entropy (mix p K) - ∑ x, p x * entropy (K x))*Real.log 2 := by
  have H (v : Y → ℝ) : divNat v (fun _ => 1) = -(entropy v * Real.log 2) := by
    simp [divNat,term,entropy,Real.negMulLog, (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  have h := to_reference p K (fun _ => 1)
  simp only [H,mul_neg,Finset.sum_neg_distrib,←mul_assoc,←Finset.sum_mul] at h
  linarith

omit [Fintype Z] in
private theorem push_comp [DecidableEq Y] [DecidableEq Z] (f : X → Y) (g : Y → Z) (p : X → ℝ) :
    push g (push f p) = push (g ∘ f) p := by
  funext z
  unfold push
  simp only [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : g (f x)=z
  · have one (y : Y) : (if g y = z then if f x = y then p x else 0 else 0) = if f x = y then p x else 0 := by
      by_cases hg : f x = y <;> simp_all
    simp [one,h,Function.comp_apply]
  · have zero (y : Y) : (if g y = z then if f x = y then p x else 0 else 0) = 0 := by
      by_cases hg : f x = y <;> simp_all
    simp [zero,h,Function.comp_apply]

private theorem entropy_inj [DecidableEq Y] (f : X → Y) (inj : Function.Injective f) (p : X → ℝ) :
    entropy (push f p) = entropy p := by
  classical
  have h (x : X) : push f p (f x) = p x := by simp [push,inj.eq_iff]
  have no (y : Y) (hy : y ∉ Finset.univ.image f) : push f p y = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    exact if_neg (fun e => hy (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,e⟩))
  unfold entropy
  congr 1
  rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (fun y _ hy =>
    show Real.negMulLog (push f p y) = 0 by rw [no y hy, Real.negMulLog_zero]),Finset.sum_image inj.injOn]
  simp only [h]

private def pair (p : X → ℝ) (q : Y → ℝ) (t : X × Y) := p t.1 * q t.2

private theorem pairH (p : X → ℝ) (q : Y → ℝ) (hp : ∑ x,p x=1) (hq : ∑y,q y=1) :
    entropy (pair p q) = entropy p + entropy q := by
  simp only [entropy,pair,Fintype.sum_prod_type,Real.negMulLog_mul,Finset.sum_add_distrib,
    ←Finset.sum_mul,←Finset.mul_sum,hp,hq,one_mul]
  ring

omit [Fintype Z] [Fintype A] in
private theorem mix_pair [DecidableEq A] (p : X → ℝ) (q : Y → ℝ) (r : Z → ℝ) (f : X × Y → A) :
    mix p (fun x => pair (push (fun y => f (x,y)) q) r) = pair (push f (pair p q)) r := by
  funext s
  simp only [mix,pair,push,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  split <;> simp [*,mul_assoc]

omit [Fintype A] in
private theorem pair_push [DecidableEq A] [DecidableEq Z] (q : Y → ℝ) (r : Z → ℝ) (f : Y → A) :
    pair (push f q) r = push (fun t : Y × Z => (f t.1,t.2)) (pair q r) := by
  funext ⟨s,t⟩
  simp only [pair,push,Fintype.sum_prod_type,Prod.mk.injEq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : f y=s <;> simp [h]

/-- Deterministic data processing with an additional independent right
factor. Translation by a fixed left word is injective on the two levels. -/
theorem submodular (p : X → ℝ) (q : Y → ℝ) (r : Z → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (hr : ∀ z, 0 ≤ r z)
    (hp1 : ∑ x,p x=1) (hq1 : ∑ y,q y=1) (hr1 : ∑ z,r z=1)
    (f : X × Y → A) (g : Y × Z → B) (left : X × B → T) (right : A × Z → T)
    (if' : ∀ x, Function.Injective (fun y => f (x,y)))
    (il : ∀ x, Function.Injective (fun b => left (x,b)))
    (assoc : ∀ x y z, right (f (x,y),z) = left (x,g (y,z))) :
    letI := Classical.decEq A
    letI := Classical.decEq B
    letI := Classical.decEq T
    entropy (push right (pair (push f (pair p q)) r)) + entropy q ≤
      entropy (push f (pair p q)) + entropy (push g (pair q r)) := by
  classical
  let K (x : X) := pair (push (fun y => f (x,y)) q) r
  let V := push g (pair q r)
  have st (x : X) : entropy (K x) = entropy q + entropy r := by
    rw [show K x = _ from rfl, pairH _ _ ((sum_push _ _).trans hq1) hr1,entropy_inj _ (if' x)]
  have sk (x : X) : push right (K x) = push (fun b => left (x,b)) V := by
    dsimp only [K]
    rw [pair_push,push_comp]
    dsimp only [V]
    rw [push_comp]
    congr 1
    funext yz
    exact assoc x yz.1 yz.2
  have hpp : ∑ a, push f (pair p q) a=1 := by rw [sum_push]; simp [pair,Fintype.sum_prod_type,←Finset.mul_sum,hq1,hp1]
  have dpi := info_push p K right hp (fun x yz => mul_nonneg (Finset.sum_nonneg (fun y _ =>
    show 0 ≤ if f (x,y)=yz.1 then q y else 0 by split <;> first | exact hq _ | rfl)) (hr _))
  simp only [info_entropy] at dpi
  rw [push_mix p K right] at dpi
  simp only [show mix p K = _ from mix_pair p q r f,
    pairH _ _ hpp hr1,st,sk,entropy_inj _ (il _),←Finset.sum_mul,hp1,one_mul] at dpi
  have pos := Real.log_pos (by norm_num : (1:ℝ)<2)
  change _ ≤ _
  dsimp only [V] at dpi
  have hh := (mul_le_mul_iff_left₀ pos).mp dpi
  linarith

def H (d r : ℝ) (x : Word) : ℝ := -rowScore d r (fun _ => 1) x

theorem H_ofFn (d r : ℝ) {n : ℕ} (x : Raw n) : H d r (List.ofFn x) = rowEntropy d r x := by
  rw [H,rowScore_as_entropy]
  simp [crossEntropy,bits,expect_zero]

private theorem left_inj (a b : ℕ) (u : Out a) : Function.Injective (fun y : Out b => join a b (u,y)) := by
  intro v z h
  have hw := (data_join u v _).mp h
  have hw' := (data_join u z _).mp rfl
  have eq := List.append_cancel_left (hw.trans hw'.symm)
  simpa only [encode_word] using congrArg (encode b) eq

private theorem right_inj (a b : ℕ) (v : Out b) : Function.Injective (fun u : Out a => join a b (u,v)) := by
  intro u z h
  have hw := (data_join u v _).mp h
  have hw' := (data_join z v _).mp rfl
  have eq := List.append_cancel_right (hw.trans hw'.symm)
  simpa only [encode_word] using congrArg (encode a) eq

/-- Diminishing entropy increments for three adjacent fixed raw segments.
All four entropies are those of ordinary, unmarked deletion outputs. -/
theorem row_submodular {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (hdr : d+r=1) (u v z : Word) :
    H d r ((u++v)++z) + H d r v ≤ H d r (u++v) + H d r (v++z) := by
  classical
  let a := u.length
  let b := v.length
  let c := z.length
  let x : Raw a := u.get
  let y : Raw b := v.get
  let t : Raw c := z.get
  let L (xz : Out a × Out (b+c)) := encode ((a+b)+c) (word a xz.1 ++ word (b+c) xz.2)
  have read (xv : Out a × Out (b+c)) : word ((a+b)+c) (L xv) = word a xv.1 ++ word (b+c) xv.2 := by
    apply word_encode
    rw [List.length_append,Nat.add_assoc]
    exact Nat.add_le_add (word_len ..) (word_len ..)
  have linj (x' : Out a) : Function.Injective (fun b' => L (x',b')) := by
    intro w v eq
    have h := (read (x',w)).symm.trans ((congrArg (word ((a+b)+c)) eq).trans (read (x',v)))
    simpa only [encode_word] using congrArg (encode (b+c)) (List.append_cancel_left h)
  have asoc (u' : Out a) (v' : Out b) (z' : Out c) :
      join (a+b) c (join a b (u',v'),z')= L (u',join b c (v',z')) := by
    apply (data_join ..).mpr
    rw [read,←(data_join u' v' _).mp rfl,←(data_join v' z' _).mp rfl,List.append_assoc]
  have nn {i : Nat} (v' : Raw i) : ∀ t',0 ≤ Krow d r v' t' := fun t' => row_nonneg d r hd hr _ _
  have sub := submodular (Krow d r x) (Krow d r y) (Krow d r t) (nn x) (nn y) (nn t)
    (Krow_total hdr x) (Krow_total hdr y) (Krow_total hdr t)
    (join a b) (join b c) L (join (a+b) c) (left_inj a b) linj asoc
  have eq {i j : Nat} (s : Raw i) (t' : Raw j) :
      push (join i j) (pair (Krow d r s) (Krow d r t')) = Krow d r (Fin.append s t') := (push_row d r s t').symm
  rw [eq,eq,eq] at sub
  have e1 (n : Nat) (w : Raw n) : entropy (Krow d r w) = H d r (List.ofFn w) := (H_ofFn d r w).symm
  simpa only [e1,List.ofFn_fin_append,x,y,t,List.ofFn_get] using sub

/-- The original index posterior entropy equals exactly the row entropy
lost by forgetting a split. -/
theorem cut_eq {d : ℝ} (u v : Word) :
    cutCost d (u++v) u.length = H d (1-d) u + H d (1-d) v - H d (1-d) (u++v) := by
  have h := row_entropy_split d (1-d) (by ring) u.get v.get
  rw [←H_ofFn,←H_ofFn,←H_ofFn,List.ofFn_fin_append,List.ofFn_get,List.ofFn_get] at h
  unfold cutCost
  rw [List.take_left,List.drop_left]
  linarith

/-- Supplying either missing part of the old trace can only make its
survivor index easier to locate. This bounds a local cut by the same
deterministic cut of the full unmarked row. -/
theorem cut_in_context {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (a u v b : Word) :
    cutCost d (u++v) u.length ≤ cutCost d ((a++u)++(v++b)) (a++u).length := by
  rw [cut_eq,cut_eq]
  have extL := row_submodular hd (sub_nonneg.mpr hd1) (by ring) a u v
  have extR := row_submodular hd (sub_nonneg.mpr hd1) (by ring) (a++u) v b
  simp only [List.append_assoc] at *
  linarith

private theorem entropy_mix (p : X → ℝ) (K : X → Y → ℝ) (hp : ∀ x,0 ≤ p x)
    (ht : ∑ x,p x=1) (hk : ∀ x y,0 ≤ K x y) :
    ∑ x, p x * entropy (K x) ≤ entropy (mix p K) := by
  have one (y : Y) : ∑ x,p x*Real.negMulLog (K x y) ≤ Real.negMulLog (mix p K y) := by
    simpa only [smul_eq_mul,mix] using Real.concaveOn_negMulLog.le_map_sum
      (fun x (_ : x ∈ Finset.univ) => hp x) ht (fun x (_ : x ∈ Finset.univ) => hk x y)
  unfold entropy
  simp only [div_eq_mul_inv,←mul_assoc,←Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun y _ => one y)) (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))

omit [Fintype A] in
private theorem marginal_product [DecidableEq A] (p : X → ℝ) (q : Y → ℝ) (f : X × Y → A) :
    push f (pair p q) = mix p (fun x => push (fun y => f (x,y)) q) := by
  funext a
  simp only [push,pair,mix,Fintype.sum_prod_type,Finset.mul_sum,mul_ite,mul_zero]

private theorem left_entropy [DecidableEq A] (p : X → ℝ) (q : Y → ℝ) (f : X × Y → A)
    (hp : ∀ x,0 ≤ p x) (ht : ∑ x,p x=1) (hq : ∀ y,0 ≤ q y) (hi : ∀ x, Function.Injective (fun y => f (x,y))) :
    entropy q ≤ entropy (push f (pair p q)) := by
  rw [marginal_product]
  have h := entropy_mix p (fun x => push (fun y => f (x,y)) q) hp ht (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => by split <;> first | exact hq _ | rfl))
  simpa only [entropy_inj _ (hi _),←Finset.sum_mul,ht,one_mul] using h

/-- Concatenation of two independent unmarked trace words has entropy at
least the entropy of either part, since a fixed translation is injective. -/
theorem row_growth {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (hdr : d+r=1) (u v : Word) :
    H d r u ≤ H d r (u++v) ∧ H d r v ≤ H d r (u++v) ∧ H d r (u++v) ≤ H d r u + H d r v := by
  classical
  have low {a b : ℕ} (x : Raw a) (y : Raw b) :
      entropy (Krow d r x) ≤ entropy (Krow d r (Fin.append x y)) ∧ entropy (Krow d r y) ≤ entropy (Krow d r (Fin.append x y)) := by
    have xp (i) := row_nonneg d r hd hr (List.ofFn x) (word a i)
    have yp (i) := row_nonneg d r hd hr (List.ofFn y) (word b i)
    rw [push_row]
    change _ ≤ entropy (push (join a b) (pair _ _)) ∧ _ ≤ entropy (push (join a b) (pair _ _))
    refine ⟨?_,left_entropy _ _ _ xp (Krow_total hdr x) yp (left_inj a b)⟩
    have swap : push (join a b) (pair (Krow d r x) (Krow d r y)) =
        push (fun uv : Out b × Out a => join a b (uv.2,uv.1)) (pair (Krow d r y) (Krow d r x)) := by
      funext o
      simp only [push,pair,Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp only [mul_comm]
    rw [swap]
    exact left_entropy _ _ _ yp (Krow_total hdr y) xp (right_inj a b)
  have e (i : Nat) (w : Raw i) : entropy (Krow d r w) = H d r (List.ofFn w) := (H_ofFn d r w).symm
  have h := low u.get v.get
  simp only [e,List.ofFn_fin_append,List.ofFn_get] at h
  refine ⟨h.1,h.2,?_⟩
  simpa [H,rowScore,expect,row,bits] using row_submodular hd hr hdr u [] v

theorem cut_nonneg {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (u v : Word) :
    0 ≤ cutCost d (u++v) u.length := by
  rw [cut_eq]
  exact sub_nonneg.mpr (row_growth hd (sub_nonneg.mpr hd1) (by ring) u v).2.2

end
end BDC.IntervalEntropy
