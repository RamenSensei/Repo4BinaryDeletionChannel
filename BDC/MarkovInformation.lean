import BDC.Endpoints
import BDC.BlockLower

/-! Block bounds for transferring genuine deletion information to an input
with the same finite marginals and greater raw entropy rate. -/
namespace BDC.MarkovInformation
open BDC.Channel BDC.Information BDC.Rate BDC.RowSplit BDC.Subadditivity BDC.EntropyMaps
open BDC.Source BDC.Cylinders Finset Filter
open scoped Topology
noncomputable section

def rawEntropy (P : Family) (n : ℕ) := entropy (marginal P n)

def rawRate (P : Family) := rate 0 P

theorem rawEntropy_eq (P : Family) (n : ℕ) : rawEntropy P n = blockInfo 0 P n := by
  simp only [rawEntropy,blockInfo,sub_zero,Endpoints.identity_info,entropy,Real.negMulLog,bits,
    sum_neg_distrib,neg_mul,←mul_div_assoc,←sum_div,neg_div]

theorem rawEntropy_tends_rate (P : Family) (hP : Stationary P) :
    Tendsto (fun n : ℕ => rawEntropy P n / n) atTop (𝓝 (rawRate P)) := by
  simpa only [rawEntropy_eq,rawRate] using blockInfo_tends_rate (d:=0) le_rfl zero_le_one P hP

variable {X Y S T : Type*} [Fintype X] [Fintype Y] [Fintype S] [Fintype T]

private def lm (q : X×Y → ℝ) (x : X) := ∑ y,q (x,y)
private def rm (q : X×Y → ℝ) (y : Y) := ∑ x,q (x,y)
private def prod (l : X → ℝ) (r : Y → ℝ) (xy : X×Y) := l xy.1 * r xy.2
private def ch (K : X → S → ℝ) (L : Y → T → ℝ) (xy : X×Y) (st : S×T) := K xy.1 st.1 * L xy.2 st.2

private theorem absprod (q : X×Y → ℝ) (nn : ∀ i,0≤q i) (i : X×Y) (h : 0<q i) :
    0 < prod (lm q) (rm q) i := mul_pos
  (h.trans_le (single_le_sum (fun y _ => nn (i.1,y)) (mem_univ i.2)))
  (h.trans_le (single_le_sum (fun x _ => nn (x,i.2)) (mem_univ i.1)))

private theorem dep (q : X×Y → ℝ) (nn : ∀ i, 0≤q i) :
    divNat q (prod (lm q) (rm q)) = (entropy (lm q)+entropy (rm q)-entropy q)*Real.log 2 := by
  have lg : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have one (i : X×Y) : term (q i) (prod (lm q) (rm q) i) =
      -Real.negMulLog (q i) - q i*Real.log (lm q i.1) - q i*Real.log (rm q i.2) := by
    rcases (nn i).eq_or_lt with h|h
    · simp [←h,term]
    · have h₁ : 0 < lm q i.1 := h.trans_le (single_le_sum (fun y _ => nn (i.1,y)) (mem_univ i.2))
      have h₂ : 0 < rm q i.2 := h.trans_le (single_le_sum (fun x _ => nn (x,i.2)) (mem_univ i.1))
      rw [term,prod,Real.log_mul h₁.ne' h₂.ne',Real.negMulLog];ring
  have left : ∑ i : X×Y,q i*Real.log (lm q i.1) = -(∑ x,Real.negMulLog (lm q x)) := by
    simp only [Fintype.sum_prod_type,←sum_mul,Real.negMulLog,neg_mul,sum_neg_distrib,neg_neg,lm]
  have right : ∑ i : X×Y,q i*Real.log (rm q i.2) = -(∑ y,Real.negMulLog (rm q y)) := by
    rw [Fintype.sum_prod_type,sum_comm];simp only [←sum_mul,Real.negMulLog,neg_mul,sum_neg_distrib,neg_neg,rm]
  simp only [divNat,one,sum_sub_distrib,sum_neg_distrib,left,right,entropy,sub_mul,add_mul,div_mul_cancel₀ _ lg]
  ring

private theorem stochastic_dpi (p q : X → ℝ) (K : X → Y → ℝ)
    (pn : ∀ x,0≤p x) (qn : ∀ x,0≤q x) (abs : ∀ x,0<p x → 0<q x)
    (kn : ∀ x y,0≤K x y) (kt : ∀ x,∑ y,K x y=1) :
    divNat (mix p K) (mix q K) ≤ divNat p q := by
  have scale (x : X) (y : Y) : term (p x*K x y) (q x*K x y) = term (p x) (q x)*K x y := by
    rcases (kn x y).eq_or_lt with z|hk
    · simp [←z,term]
    rcases (pn x).eq_or_lt with z|hp
    · simp [←z,term]
    · simp only [term,Real.log_mul hp.ne' hk.ne',Real.log_mul (abs x hp).ne' hk.ne'];ring
  calc
    _ ≤ ∑ y,divNat (fun x => p x*K x y) (fun x => q x*K x y) := by
      apply sum_le_sum;intro y _
      exact log_sum _ _ (fun x=>mul_nonneg (pn x) (kn x y)) (fun x=>mul_nonneg (qn x) (kn x y)) fun x h =>
        mul_pos (abs x (pos_of_mul_pos_left h (kn x y))) (pos_of_mul_pos_right h (pn x))
    _ = _ := by unfold divNat;rw [sum_comm];simp only [scale,←mul_sum,kt,mul_one]

omit [Fintype S] in
private theorem out_lm (q : X×Y → ℝ) (K : X → S → ℝ) (L : Y → T → ℝ) (lt : ∀ y,∑ t,L y t=1) :
    lm (mix q (ch K L)) = mix (lm q) K := by
  funext s
  unfold lm mix
  rw [sum_comm]
  simp only [ch,←mul_assoc,←mul_sum,lt,mul_one,Fintype.sum_prod_type,←sum_mul]

omit [Fintype T] in
private theorem out_rm (q : X×Y → ℝ) (K : X → S → ℝ) (L : Y → T → ℝ) (kt : ∀ x,∑ s,K x s=1) :
    rm (mix q (ch K L)) = mix (rm q) L := by
  funext t
  unfold rm mix
  rw [sum_comm]
  simp only [ch,←mul_sum,←sum_mul,kt,one_mul]
  simp only [Fintype.sum_prod_type,sum_mul]
  rw [sum_comm]

omit [Fintype S] [Fintype T] in
private theorem out_prod (l : X → ℝ) (r : Y → ℝ) (K : X → S → ℝ) (L : Y → T → ℝ) :
    mix (prod l r) (ch K L) = prod (mix l K) (mix r L) := by
  funext st
  simp only [mix,prod,ch,Fintype.sum_prod_type,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- The two separate deletion rows cannot increase the mutual dependence of
their input blocks. The joint input may have arbitrary support. -/
private theorem dependence_contract (q : X×Y → ℝ) (K : X → S → ℝ) (L : Y → T → ℝ)
    (nn : ∀ i,0≤q i) (kn : ∀ x s,0≤K x s) (ln : ∀ y t,0≤L y t)
    (kt : ∀ x,∑ s,K x s=1) (lt : ∀ y,∑ t,L y t=1) :
    entropy (mix (lm q) K)+entropy (mix (rm q) L)-entropy (mix q (ch K L)) ≤
      entropy (lm q)+entropy (rm q)-entropy q := by
  have pn (i) : 0≤ prod (lm q) (rm q) i := mul_nonneg (sum_nonneg (fun _ _=>nn _)) (sum_nonneg (fun _ _=>nn _))
  have jn i a : 0≤ch K L i a := mul_nonneg (kn ..) (ln ..)
  have jt i : ∑ a,ch K L i a=1 := by simp only [ch,Fintype.sum_prod_type,←mul_sum,lt,mul_one,kt]
  have nonneg a : 0≤mix q (ch K L) a := sum_nonneg (fun i _ => mul_nonneg (nn i) (jn i a))
  have dp := stochastic_dpi q (prod (lm q) (rm q)) (ch K L) nn pn (absprod q nn) jn jt
  rw [out_prod,←out_lm _ _ _ lt,←out_rm _ _ _ kt,dep _ nonneg,dep _ nn,out_lm _ _ _ lt,out_rm _ _ _ kt] at dp
  exact le_of_mul_le_mul_right dp (Real.log_pos (by norm_num))

private theorem count_of_marg {n m : ℕ} (u : Out n×Out m → ℝ) (k : Fin (n+1)) :
    push IndependentBlocks.count u k =
    ∑ y : Out n,if (word n y).length=k.val then lm u y else 0 := by
  classical
  unfold push
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl;intro y _
  by_cases h : (word n y).length=k.val <;> simp [IndependentBlocks.count,leftCount,Fin.ext_iff,h,lm]

/-- For arbitrary dependence between adjacent input blocks, the loss from
ignoring the boundary is at most the binomial count entropy plus the mutual
dependence of the two raw blocks. -/
theorem conditional_split {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (P : Family) (hP : Stationary P) (n m : ℕ) :
    rawEntropy P (n+m)-blockInfo d P (n+m) ≤
      (rawEntropy P n-blockInfo d P n)+(rawEntropy P m-blockInfo d P m)+IndependentBlocks.cost d (1-d) n := by
  classical
  let r := 1-d
  have hr : 0≤r := sub_nonneg.mpr hd1
  have dr : d+r=1 := by dsimp [r];ring
  let p := marginal P (n+m)
  let e := Fin.appendEquiv (α:=Bool) n m
  let q (xy : Raw n×Raw m) := p (e xy)
  let l := marginal P n
  let u := marginal P m
  let K := @Krow d r n
  let L := @Krow d r m
  let J := mix q (ch K L)
  have nn i : 0≤q i := marginal_nonneg _ _ _
  have tot : ∑ i,q i=1 := (e.sum_comp p).trans (marginal_total _ hP _)
  have leq : lm q=l := by
    funext x;change (∑ y : Raw m, mass P (List.ofFn (Fin.append x y)))=_
    simp only [List.ofFn_fin_append,sum_suffix _ hP];rfl
  have req : rm q=u := by
    funext y;change (∑ x : Raw n, mass P (List.ofFn (Fin.append x y)))=_
    simp only [List.ofFn_fin_append,sum_prefix _ hP];rfl
  have kn x y : 0≤K x y := row_nonneg _ _ hd hr _ _
  have ln x y : 0≤L x y := row_nonneg _ _ hd hr _ _
  have kt x : ∑y,K x y=1 := Krow_total dr x
  have lt x : ∑y,L x y=1 := Krow_total dr x
  have jn z : 0≤J z := sum_nonneg (fun i _ => mul_nonneg (nn i) (mul_nonneg (kn ..) (ln ..)))
  have jt : ∑ z,J z=1 := by
    unfold J mix;rw [sum_comm];simp only [←mul_sum,ch,Fintype.sum_prod_type,lt,mul_one,kt,tot]
  have hn := dependence_contract q K L nn kn ln kt lt
  have pairH : entropy q = entropy p := by
    unfold entropy;rw [←e.sum_comp (fun j => Real.negMulLog (p j))]
  rw [leq,req,pairH] at hn
  let lhs := mix l K
  let rhs := mix u L
  let independent := prod lhs rhs
  have lmEq : lm J=lm independent := by
    rw [show lm J=mix l K by rw [←leq];exact out_lm q K L lt]
    have rt : ∑ z,rhs z=1 := IndependentBlocks.mix_total d r ⟨u,marginal_nonneg _ _,marginal_total _ hP _⟩ dr
    funext y;simp [lm,independent,prod,←mul_sum,rt,lhs]
  have cnt : push IndependentBlocks.count J = fun y : Fin (n+1) => binMass d r n y.val := by
    funext k
    rw [count_of_marg,lmEq,← count_of_marg]
    exact IndependentBlocks.length_cost d r ⟨l,marginal_nonneg _ _,marginal_total _ hP _⟩
      ⟨u,marginal_nonneg _ _,marginal_total _ hP _⟩ dr k
  have inj : Function.Injective (fun t : Out n×Out m => (join n m t,IndependentBlocks.count t)) :=
    fun {a b} h => split_injective n m (congrArg (fun z : Out (n+m) × Fin (n+1) => (z.1,z.2.val)) h)
  have hidden := entropy_injective_pair J jn jt (join n m) IndependentBlocks.count inj
  have joinEq : push (join n m) J = IndependentBlocks.mix d r p := by
    rw [show push (join n m) J=mix q (fun i => push (join n m) (ch K L i)) from (push_mix ..).symm]
    have rows (i : Raw n×Raw m) : push (join n m) (ch K L i)=Krow d r (e i) := (push_row d r i.1 i.2).symm
    funext y;simp only [rows,mix];exact e.sum_comp (fun i=>p i*Krow d r i y)
  rw [joinEq,cnt] at hidden
  have rowBound (x : Raw n) (y : Raw m) : rowEntropy d r (Fin.append x y) ≤ rowEntropy d r x+rowEntropy d r y := by
    unfold rowEntropy
    rw [push_row,←entropy_product _ _ (kt x) (lt y)]
    exact entropy_image _ (fun z => mul_nonneg (kn ..) (ln ..)) _
  have sums : (∑ z,p z*rowEntropy d r z) ≤ (∑ x,l x*rowEntropy d r x)+∑ y,u y*rowEntropy d r y := by
    rw [←e.sum_comp]
    calc
      _ ≤ ∑ xy : Raw n×Raw m, q xy*(rowEntropy d r xy.1 + rowEntropy d r xy.2) :=
        sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (rowBound ..) (nn xy)
      _ = _ := by
        rw [←leq,←req];simp only [mul_add,sum_add_distrib,Fintype.sum_prod_type,lm,rm,sum_mul]
        congr 1
        exact sum_comm
  change entropy p - mutualInfoBits d r p ≤ (entropy l-mutualInfoBits d r l)+(entropy u-mutualInfoBits d r u)+_
  simp only [IndependentBlocks.info_entropy]
  change entropy J ≤ entropy (IndependentBlocks.mix d r p)+IndependentBlocks.cost d r n at hidden
  change entropy (IndependentBlocks.mix d r l)+entropy (IndependentBlocks.mix d r u)-entropy J ≤ entropy l+entropy u-entropy p at hn
  dsimp only [r] at *
  linarith

/-- The lower bound holds for every stationary input. Its finite-block
penalty uses the actual entropy of the unobserved survivor count. -/
theorem rate_lower {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {P : Family} (hP : Stationary P) {m : ℕ} (hm : 0<m) :
    rawRate P-(rawEntropy P m-blockInfo d P m+IndependentBlocks.cost d (1-d) m)/m ≤ rate d P := by
  let D (n : ℕ) := rawEntropy P n - blockInfo d P n
  let B := D m + IndependentBlocks.cost d (1-d) m
  have rep (k : ℕ) : D (k*m) ≤ D 0+k*B := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Nat.add_comm]
      have h := conditional_split hd hd1 P hP m (k*m)
      change D (m+k*m)≤D m+D (k*m)+_ at h
      push_cast;dsimp only [B] at *;linarith
  have go : Tendsto (fun k : ℕ => k*m) atTop atTop :=
    tendsto_atTop_mono (f:=fun k : ℕ => k) (fun k => Nat.le_mul_of_pos_right _ hm) tendsto_id
  have lower := ((rawEntropy_tends_rate P hP).sub (blockInfo_tends_rate hd hd1 P hP)).comp go
  have upper := ((tendsto_const_div_atTop_nhds_zero_nat (D 0)).comp go).add (tendsto_const_nhds (x:=B/(m:ℝ)))
  simp only [zero_add] at upper
  have cap : rawRate P-rate d P ≤ B/(m:ℝ) := by
    apply le_of_tendsto_of_tendsto lower upper
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    have mp : (0:ℝ)<m := Nat.cast_pos.mpr hm
    have kp : (0:ℝ)<k := Nat.cast_pos.mpr hk
    change rawEntropy P (k*m)/((k*m:ℕ):ℝ)-blockInfo d P (k*m)/((k*m:ℕ):ℝ) ≤ D 0/((k*m:ℕ):ℝ)+B/m
    rw [←sub_div,Nat.cast_mul]
    change D (k*m)/_ ≤ _
    rw [div_le_iff₀ (mul_pos kp mp)]
    exact (rep k).trans_eq (by field_simp [kp.ne',mp.ne'])
  dsimp [B,D] at cap
  linarith

/-- Two stationary inputs can be compared using one common block marginal
and an input-entropy-rate lower bound. -/
theorem transfer {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {P Q : Family} (hQ : Stationary Q) {m : ℕ} (hm : 0<m)
    (matchBlock : marginal P m=marginal Q m) (dominates : rawRate P≤rawRate Q) :
    rawRate P - (rawEntropy P m-blockInfo d P m+IndependentBlocks.cost d (1-d) m)/m ≤ rate d Q := by
  have h := rate_lower hd hd1 hQ hm
  simpa only [rawEntropy,blockInfo,←matchBlock] using (sub_le_sub_right dominates _).trans h

end
end BDC.MarkovInformation
