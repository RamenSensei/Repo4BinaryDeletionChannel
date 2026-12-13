import BDC.Decoding

/-! A finite code for positive binary deletion capacity. At a fixed message
size t, two run lengths carry independently chosen t-ary symbols. The length
of the final zero run makes all transmitted words the same length. -/
namespace BDC.RunCode
open BDC.Channel BDC.Information BDC.AntiConcentration BDC.BinomialEntropy BDC.Decoding Finset
open scoped Classical
noncomputable section

abbrev Msg (t : ℕ) := Fin t × Fin t
def len (t : ℕ) (i : Fin t) := (t+i.val)*t^2
def pad (t : ℕ) (x : Msg t) := (3*t-x.1.val-x.2.val)*t^2
def block (t : ℕ) := 5*t*t^2
def send (t : ℕ) (x : Msg t) : Word :=
  List.replicate (len t x.1) false ++ List.replicate (len t x.2) true ++ List.replicate (pad t x) false

theorem length_send (t : ℕ) (x : Msg t) : (send t x).length = block t := by
  simp only [send,List.length_append,List.length_replicate,len,pad,block,← Nat.add_mul]
  congr 1; omega

def rawCode (t : ℕ) (x : Msg t) : Raw (block t) := fun j=> (send t x).get (j.cast (length_send t x).symm)
theorem raw_word (t : ℕ) (x : Msg t) : List.ofFn (rawCode t x) = send t x := by
  apply List.ext_getElem <;> simp [rawCode,length_send]

def closeTo (r : ℝ) (t : ℕ) (i : Fin t) (k : ℕ) : Prop :=
  |(k:ℝ)-(len t i:ℝ)*r| < (t:ℝ)^2*r/3

theorem close_unique {r : ℝ} (hr : 0 < r) {t : ℕ} (ht : 0<t) {i j : Fin t} {k : ℕ}
    (hi : closeTo r t i k) (hj : closeTo r t j k) : i=j := by
  have one (a b : Fin t) (ha : closeTo r t a k) (hb : closeTo r t b k) : ¬ a.val < b.val := by
    intro ord
    have le : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast ord
    have pos : 0 < (t:ℝ)^2*r := by positivity
    rw [closeTo,abs_lt] at ha hb
    simp only [len,Nat.cast_mul,Nat.cast_add,Nat.cast_pow] at ha hb
    nlinarith [mul_le_mul_of_nonneg_right le pos.le]
  exact Fin.ext (by have := one i j hi hj;have := one j i hj hi;omega)

def Agrees (r : ℝ) (t : ℕ) (x : Msg t) (y : Word) : Prop :=
  closeTo r t x.1 (y.idxOf true) ∧ closeTo r t x.2 (y.count true)

def decode (r : ℝ) (t : ℕ) (ht : 0<t) (y : Word) : Msg t :=
  if h : ∃ x, Agrees r t x y then h.choose else (⟨0,ht⟩,⟨0,ht⟩)

theorem dec_correct {r : ℝ} (hr : 0 < r) {t : ℕ} (ht : 0<t) {x : Msg t} {k l s : ℕ}
    (hk : closeTo r t x.1 k) (hl : closeTo r t x.2 l) :
    decode r t ht (List.replicate k false ++ List.replicate l true ++ List.replicate s false) = x := by
  have pos : 0<l := by
    by_contra! h
    have e : l=0 := by omega
    rw [closeTo,e,abs_lt] at hl
    simp only [len,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_zero,zero_sub] at hl
    have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
    have sc : 0 < (t:ℝ)^2*r := by positivity
    nlinarith [mul_le_mul_of_nonneg_right t1 sc.le,mul_nonneg (Nat.cast_nonneg x.2.val) sc.le]
  let y := List.replicate k false ++ List.replicate l true ++ List.replicate s false
  have idx : y.idxOf true = k := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    simp [y,List.append_assoc,List.replicate_succ,List.idxOf_append_of_notMem]
  have zeroes (N : ℕ) : (List.replicate N false).count true = 0 := by
    induction N <;> simp [List.replicate_succ, *]
  have ct : y.count true = l := by simp [y,zeroes]
  have matchX : Agrees r t x y := by simpa only [Agrees,idx,ct] using And.intro hk hl
  have ex : ∃ z, Agrees r t z y := ⟨x,matchX⟩
  change decode r t ht y=x
  rw [decode,dif_pos ex]
  exact Prod.ext (close_unique hr ht ex.choose_spec.1 matchX.1) (close_unique hr ht ex.choose_spec.2 matchX.2)

theorem counts_replicate (d r : ℝ) (b : Bool) (n : ℕ) (f : Word → ℝ) :
    expect d r (List.replicate n b) f = countExpect d r n (fun k => f (List.replicate k b)) := by
  rw [← List.length_replicate (a:=b) (n:=n)] at ⊢
  simp only [List.length_replicate]
  have e := expect_length d r (List.replicate n b) (fun k => f (List.replicate k b))
  rw [List.length_replicate] at e
  apply Eq.trans _ e
  apply expect_congr_sublist;intro z hz
  obtain ⟨j,_,rfl⟩ := List.sublist_replicate_iff.mp hz
  simp

/-- At sufficiently large t the failure probability of either measured run
is at most 1/16, directly from its true binomial variance. -/
theorem one_run {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (hdr : d+r=1) (t : ℕ) (hlarge : 300 ≤ t*r) (i : Fin t) :
    countExpect d r (len t i) (fun k=> if closeTo r t i k then 0 else 1) ≤ 1/16 := by
  let n := len t i
  let δ := (t:ℝ)^2*r/3
  have tp : 0 < (t:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have dp : 0 < δ := by dsimp [δ];positivity
  have pt (k : ℕ) : (if closeTo r t i k then (0:ℝ) else 1) ≤
      ((k:ℝ)-(n:ℝ)*r)^2 / δ^2 := by
    split_ifs with h
    · positivity
    · change ¬ |_ - _| < δ at h
      rw [le_div_iff₀ (sq_pos_of_pos dp),one_mul]
      exact (sq_le_sq₀ dp.le (abs_nonneg _)).mpr (not_lt.mp h) |>.trans_eq (sq_abs _)
  have b := count_mono d r hd hr.le n _ _ pt
  have e : countExpect d r n (fun k=>((k:ℝ)-n*r)^2/δ^2) = (n*r*d)/δ^2 := by
    have linear := countExpect_linear d r (δ^2)⁻¹ 0 n (fun k=>((k:ℝ)-n*r)^2) (fun _=>0)
    simpa only [zero_mul,add_zero,centered_second_moment d r hdr,sub_self,zero_pow (by decide : 2≠0),
      div_eq_inv_mul] using linear
  apply b.trans
  rw [e,div_le_iff₀ (sq_pos_of_pos dp)]
  have it : (i.val:ℝ) ≤ t := by exact_mod_cast i.isLt.le
  have nn : (n:ℝ) ≤ 2*t*(t:ℝ)^2 := by
    simp only [n,len,Nat.cast_mul,Nat.cast_add,Nat.cast_pow]
    nlinarith [mul_le_mul_of_nonneg_right it (sq_nonneg (t:ℝ))]
  have d1 : d ≤ 1 := by linarith
  have big := mul_le_mul_of_nonneg_right hlarge (by positivity : 0 ≤ (t:ℝ)^3*r)
  have up := mul_le_mul_of_nonneg_right nn hr.le
  dsimp [δ];nlinarith [mul_le_mul_of_nonneg_left d1 (mul_nonneg (Nat.cast_nonneg n) hr.le)]

end
end BDC.RunCode
