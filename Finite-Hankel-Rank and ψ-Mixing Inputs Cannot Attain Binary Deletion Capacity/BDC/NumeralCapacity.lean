import BDC.BlockLower
import BDC.Endpoints
import BDC.Decoding

/-! A bounded random input length for the actual unmarked deletion channel.
Both the input and the output may have length zero. -/
namespace BDC.NumeralCapacity
open BDC.Rate BDC.Information BDC.Channel BDC.RowSplit BDC.Subadditivity BDC.EntropyMaps Finset
noncomputable section
open scoped Classical

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def infoBits (p : X → ℝ) (K : X → Y → ℝ) := entropy (mix p K) - ∑ x,p x*entropy (K x)

theorem infoBits_row (d r : ℝ) {k : ℕ} (p : Raw k → ℝ) :
    infoBits p (Krow d r) = mutualInfoBits d r p := (IndependentBlocks.info_entropy ..).symm

omit [Fintype Y] in
theorem mix_nonneg {p : X → ℝ} {K : X → Y → ℝ} (hp : ∀ x,0≤p x) (hk : ∀ x y,0≤K x y) (y : Y) :
    0≤mix p K y := sum_nonneg (fun x _ => mul_nonneg (hp x) (hk x y))

theorem mix_total {p : X → ℝ} {K : X → Y → ℝ} (ht : ∑ x,p x=1) (kt : ∀ x,∑ y,K x y=1) :
    ∑ y,mix p K y=1 := by unfold mix;rw [sum_comm];simp only [←mul_sum,kt,mul_one,ht]

omit [Fintype Z] in
theorem mix_assoc (p : X → ℝ) (T : X → Y → ℝ) (K : Y → Z → ℝ) :
    mix p (fun x=>mix (T x) K)=mix (mix p T) K := by
  funext z;unfold mix;simp only [mul_sum,sum_mul,mul_assoc];rw [sum_comm]

theorem preprocess (p : X → ℝ) (T : X → Y → ℝ) (K : Y → Z → ℝ)
    (pn : ∀ x,0≤p x) (tn : ∀ x y,0≤T x y) (tt : ∀ x,∑ y,T x y=1) (kn : ∀ y z,0≤K y z) :
    infoBits p (fun x => mix (T x) K) ≤ infoBits (mix p T) K := by
  have one (x) : ∑ y,T x y*entropy (K y) ≤ entropy (mix (T x) K) := by
    have j (z) : ∑ y,T x y*Real.negMulLog (K y z) ≤ Real.negMulLog (mix (T x) K z) := by
      simpa only [smul_eq_mul,mix] using Real.concaveOn_negMulLog.le_map_sum
        (fun y (_ : y∈univ) => tn x y) (tt x) (fun y (_ : y∈univ)=> kn y z)
    unfold entropy;simp only [div_eq_mul_inv,←mul_assoc,←sum_mul,mul_sum]
    rw [sum_comm];exact mul_le_mul_of_nonneg_right (sum_le_sum (fun z _=>j z)) (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))
  rw [infoBits,infoBits,mix_assoc];apply sub_le_sub_left
  calc
    _ = ∑ x,p x*∑ y,T x y*entropy (K y) := by unfold mix;simp only [sum_mul,mul_sum,mul_assoc];rw [sum_comm]
    _ ≤ _ := sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (one x) (pn x))

theorem entropy_card [Nonempty X] (p : X→ℝ) (pn : ∀x,0≤p x) (pt : ∑ x,p x=1) :
    entropy p ≤ bits (Fintype.card X) := by
  let c : ℝ := Fintype.card X
  have hc : 0<c := by dsimp [c];exact_mod_cast Fintype.card_pos
  have g := Decoding.gibbs_sub p (Decoding.uniform X) pn (fun _ => (inv_pos.mpr hc).le) pt
    (Decoding.uniform_total X).le (fun _ _=>inv_pos.mpr hc)
  simp only [divNat,term,Decoding.uniform,Real.log_inv,sub_neg_eq_add,mul_add,sum_add_distrib,←sum_mul,pt,one_mul] at g
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  simp only [Real.negMulLog,neg_mul,sum_neg_distrib];linarith

theorem entropy_mix_upper (p : X→ℝ) (K : X→Y→ℝ) (pn : ∀ x,0≤p x) (kn : ∀ x y,0≤K x y)
    (kt : ∀ x,∑ y,K x y=1) :
    entropy (mix p K) ≤ entropy p + ∑ x,p x*entropy (K x) := by
  let J (v : X×Y) := p v.1 * K v.1 v.2
  have e : push Prod.snd J = mix p K := by funext y;simp [push,mix,J,Fintype.sum_prod_type]
  have low := entropy_image J (fun v => mul_nonneg (pn v.1) (kn ..)) Prod.snd
  rw [e] at low
  apply low.trans_eq
  simp only [entropy,J,Real.negMulLog_mul,Fintype.sum_prod_type,sum_add_distrib,←sum_mul,←mul_sum,kt,one_mul,
    mul_div_assoc',←sum_div,←add_div]

theorem entropy_inj (f : X→Y) (hin : Function.Injective f) (p : X→ℝ) : entropy (push f p)=entropy p := by
  have one (x:X) : push f p (f x)=p x := by simp [push,hin.eq_iff]
  have zero (y:Y) (hy : y ∉ univ.image f) : push f p y=0 :=
    sum_eq_zero fun x _ => if_neg (fun e => hy (mem_image.mpr ⟨x,mem_univ _,e⟩))
  unfold entropy;congr 1
  rw [←sum_subset (subset_univ (univ.image f)) (fun y _ hy =>
    show Real.negMulLog (push f p y)=0 by rw [zero y hy,Real.negMulLog_zero]),sum_image hin.injOn]
  simp only [one]

abbrev Dyn (N : ℕ) := (k : Fin (N+1)) × Raw k.val

def fromWord {N : ℕ} (x : Word) (hx : x.length≤N) : Dyn N := ⟨⟨x.length,by omega⟩,x.get⟩

def rowN (d : ℝ) (N : ℕ) (u : Dyn N) (y : Out N) := row d (1-d) (List.ofFn u.2) (word N y)

private def incl {k N : ℕ} (_h : k≤N) (y : Out k) : Out N := encode N (word k y)

private theorem word_incl {k N : ℕ} (h : k≤N) (y : Out k) : word N (incl h y)=word k y :=
  word_encode _ _ ((word_len _ _).trans h)

private theorem incl_inj {k N : ℕ} (h : k≤N) : Function.Injective (incl h) := by
  intro a b eq
  have e := congrArg (word N) eq
  simp only [word_incl] at e
  simpa only [encode_word] using congrArg (encode k) e

private theorem fixed_row (d : ℝ) (N : ℕ) (k : Fin (N+1)) (x : Raw k.val) :
    rowN d N ⟨k,x⟩ = push (incl (show k.val≤N by omega)) (Krow d (1-d) x) := by
  funext y
  let inc := incl (show k.val≤N by omega)
  by_cases h : (word N y).length≤k.val
  · let z := encode k.val (word N y)
    have ez : word k.val z=word N y := word_encode _ _ h
    have he : inc z=y := by change encode N (word k.val z)=y;rw [ez,encode_word]
    change row d (1-d) _ _ = push inc _ y
    rw [←he];simp [push,inc,(incl_inj _).eq_iff,Krow,word_incl]
  · have zero : ∀ z,inc z≠y := by
      intro z e;apply h;rw [←e];exact (word_incl _ z).symm ▸ word_len _ _
    have no : ¬ (word N y).Sublist (List.ofFn x) := fun s => h (by simpa using s.length_le)
    simp [rowN,row_zero_of_not_sublist _ _ _ _ no,push,←show inc=incl (show k.val≤N by omega) from rfl,zero]

private theorem fixed_info (d : ℝ) (N : ℕ) (k : Fin (N+1)) (p : Raw k.val→ℝ) :
    infoBits p (fun x=>rowN d N ⟨k,x⟩) = mutualInfoBits d (1-d) p := by
  simp only [fixed_row,infoBits,push_mix,entropy_inj _ (incl_inj _)]
  exact infoBits_row d (1-d) p

theorem rowN_total (d : ℝ) (N : ℕ) (u : Dyn N) : ∑ y,rowN d N u y=1 := by
  obtain ⟨k,x⟩ := u
  rw [fixed_row,sum_push];exact Krow_total (by ring) x

theorem bin_sum (s : ℝ) (M : ℕ) (f : ℕ→ℝ) :
    (∑ k : Fin (M+1),binMass (1-s) s M k.val*f k.val) = countExpect (1-s) s M f := by
  rw [Fin.sum_univ_eq_sum_range (fun k => binMass _ _ M k*f k),AntiConcentration.sum_bin_test]

theorem bin_total (s : ℝ) (M : ℕ) : ∑ k : Fin (M+1),binMass (1-s) s M k.val=1 := by
  have c : countExpect (1-s) s M (fun _=>1)=1 := by
    induction M with
    | zero => rfl
    | succ M ih => simp only [countExpect,ih];ring
  simpa only [mul_one] using (bin_sum s M (fun _=>1)).trans c

private theorem cap_block {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (N : ℕ) (k : Fin (N+1)) (p : InputLaw k.val) :
    mutualInfoBits d (1-d) p.val ≤ capacity d*k.val + bits (N+1:ℝ) := by
  have ep : 0<Real.log 2 := Real.log_pos (by norm_num)
  have bound : IndependentBlocks.cost d (1-d) k.val ≤ bits (N+1:ℝ) := by
    have e : 1-(1-d)=d := by ring
    have c := entropy_card (fun i : Fin (k.val+1) => binMass d (1-d) k.val i.val)
      (fun i => AntiConcentration.atom_nonneg _ _ hd (sub_nonneg.mpr hd1) _ _) (by simpa only [e] using bin_total (1-d) k.val)
    exact c.trans (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by simp;exact Nat.le_of_lt_succ k.isLt)) ep.le)
  by_cases hk : k.val=0
  · have et : ∀ a : Raw k.val,p.val a=1 := by
      intro a
      have sub : Subsingleton (Raw k.val) := by rw [hk];infer_instance
      simpa only [Fintype.sum_subsingleton p.val a] using p.property.2
    have e' : mutualInfoBits d (1-d) p.val = 0 := by
      rw [←infoBits_row];unfold infoBits
      have sub : Subsingleton (Raw k.val) := by rw [hk];infer_instance
      let x : Raw k.val := fun _=>false
      have out : mix p.val (Krow d (1-d))=Krow d (1-d) x := by funext y;simp [mix,Fintype.sum_subsingleton _ x,et]
      rw [out,Fintype.sum_subsingleton _ x,et,one_mul,sub_self]
    rw [e',hk,Nat.cast_zero,mul_zero,zero_add];exact div_nonneg (Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) N;linarith)) ep.le
  · have c := IndependentBlocks.finite_block_lower hd hd1 k.val (Nat.pos_of_ne_zero hk)
    have u := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk) : (0:ℝ)<k.val)).mp c
    linarith [le_blockCapacity d k.val p]

/-- Arbitrary probability on every raw binary word of length at most N.
The two logarithms pay for the length of the input and the possible
finite-block excess of deletion capacity. -/
theorem variable_upper {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (N : ℕ)
    (p : Dyn N→ℝ) (pn : ∀u,0≤p u) (pt : ∑ u,p u=1) :
    infoBits p (rowN d N) ≤ capacity d * (∑ u,p u*(u.1.val:ℝ)) + 2*bits (N+1:ℝ) := by
  let w (k : Fin (N+1)) := ∑ x : Raw k.val,p ⟨k,x⟩
  let q (k : Fin (N+1)) (x : Raw k.val) := if w k=0 then Decoding.uniform (Raw k.val) x else p ⟨k,x⟩/w k
  have wn k : 0≤w k := sum_nonneg (fun _ _=>pn _)
  have wt : ∑ k,w k=1 := (Fintype.sum_sigma p).symm.trans pt
  have qn (k) (x) : 0≤q k x := by unfold q;split;exact inv_nonneg.mpr (Nat.cast_nonneg _);exact div_nonneg (pn _) (wn _)
  have qt k : ∑ x,q k x=1 := by
    by_cases h : w k=0
    · simp [q,h,Decoding.uniform_total]
    · simp only [q,h,if_false,←sum_div];exact div_self h
  have mulq (k) (x) : w k*q k x=p ⟨k,x⟩ := by
    by_cases h : w k=0
    · rw [h,zero_mul];exact le_antisymm (pn _) ((single_le_sum (fun y _ => pn ⟨k,y⟩) (mem_univ x)).trans_eq h)
    · simp only [q,h,if_false];field_simp
  let K (k : Fin (N+1)) (x : Raw k.val) := rowN d N ⟨k,x⟩
  let V (k : Fin (N+1)) := mix (q k) (K k)
  have kn k x y : 0≤K k x y := row_nonneg _ _ hd (sub_nonneg.mpr hd1) _ _
  have vn k : ∀y,0≤V k y := mix_nonneg (qn k) (kn k)
  have vt k : ∑y,V k y=1 := mix_total (qt k) (fun x=>rowN_total d N _)
  have out : mix w V=mix p (rowN d N) := by
    funext y;simp only [V,mix,K,mul_sum,←mul_assoc,mulq,Fintype.sum_sigma]
  have loss : (∑ k,w k*∑x,q k x*entropy (K k x))=∑u,p u*entropy (rowN d N u) := by
    simp only [mul_sum,←mul_assoc,mulq,Fintype.sum_sigma,K]
  have hidden := entropy_mix_upper w V wn vn vt
  rw [out] at hidden
  have wlim : entropy w≤bits (N+1:ℝ) := by simpa using entropy_card w wn wt
  have sub (k) := cap_block hd hd1 N k ⟨q k,qn k,qt k⟩
  have levels := sum_le_sum (s:=univ) (fun k _=>mul_le_mul_of_nonneg_left (sub k) (wn k))
  simp only [←fixed_info d N,infoBits,mul_sub,sum_sub_distrib] at levels
  have target : (∑ k, w k*(capacity d*(k.val:ℝ)+bits (N+1:ℝ))) =
      capacity d*(∑ u,p u*(u.1.val:ℝ))+bits (N+1:ℝ) := by
    simp only [mul_add,mul_left_comm (w _) (capacity d),sum_add_distrib,←mul_sum,←sum_mul,wt,one_mul,
      Fintype.sum_sigma,w]
  rw [target] at levels
  change (∑k,w k*entropy (V k))-(∑k,w k*∑x,q k x*entropy (K k x))≤_ at levels
  rw [loss] at levels
  unfold infoBits;linarith

theorem input_upper {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (N : ℕ)
    (p : X→ℝ) (pn : ∀x,0≤p x) (pt : ∑x,p x=1)
    (T : X→Dyn N→ℝ) (tn : ∀x y,0≤T x y) (tt : ∀ x,∑ y,T x y=1) :
    infoBits p (fun x=>mix (T x) (rowN d N)) ≤
      capacity d*(∑ u,mix p T u*(u.1.val:ℝ))+2*bits (N+1:ℝ) :=
  (preprocess p T _ pn tn tt (fun _ _ =>row_nonneg _ _ hd (sub_nonneg.mpr hd1) _ _)).trans
    (variable_upper hd hd1 N _ (mix_nonneg pn tn) (mix_total pt tt))

end
end BDC.NumeralCapacity
