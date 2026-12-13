import BDC.AlternatingEntropyDefinitions
import BDC.Fair
import BDC.AntiConcentration
import BDC.RowSplit
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-! Entropy estimates for a mixture of binomial survivor counts with parameters
λ/M. All limit expressions below use only a fixed finite set of coordinates. -/
namespace BDC.PoissonEntropyLimit
open BDC.Channel BDC.AntiConcentration BDC.RowSplit Finset Filter
open scoped Topology BigOperators
noncomputable section

def b (lam : ℝ) (M k : ℕ) : ℝ := binMass (1-lam/M) (lam/M) M k
def pois (lam : ℝ) (k : ℕ) : ℝ := Real.exp (-lam) * lam^k / k.factorial

def entropyPrefix (B : ℕ) (f : ℕ→ℝ) := (∑ k ∈ range B, Real.negMulLog (f k))/Real.log 2

def upper (B : ℕ) (lam : ℝ) (f : ℕ→ℝ) :=
  ((∑ k ∈ range B, Real.negMulLog (f k)) + Real.log 2*(lam+1-∑ k ∈ range B, ((k:ℝ)+1)*f k)
    + (1/2:ℝ)^B)/Real.log 2

def positivePart (f : ℕ→ℝ) (k : ℕ) := if k=0 then 0 else f k/(1-f 0)
def convolution (f : ℕ→ℝ) (k : ℕ) := ∑ t ∈ range (k+1),f t*f (k-t)
def mix {I : Type*} [Fintype I] (w : I→ℝ) (f : I→ℕ→ℝ) (k : ℕ) := ∑ i,w i*f i k

theorem point_limit (lam : ℝ) (k : ℕ) : Tendsto (fun M => b lam M k) atTop (𝓝 (pois lam k)) := by
  have t : Tendsto (fun M : ℕ => M*(lam/M)) atTop (𝓝 lam) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with M hM
    have pos : (0:ℝ)<M := Nat.cast_pos.mpr hM
    field_simp
  simpa only [b,pois,bin_formula] using ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop k t

private theorem gibbs (p q : ℝ) (hp : 0≤p) (hq : 0<q) : Real.negMulLog p ≤ -p*Real.log q + q := by
  by_cases z : p=0
  · simp [z,hq.le]
  have t := Real.log_le_sub_one_of_pos (div_pos hq (lt_of_le_of_ne hp (Ne.symm z)))
  rw [Real.log_div hq.ne' z] at t
  have s := mul_le_mul_of_nonneg_right t hp
  simp only [sub_mul,div_mul_cancel₀ _ z,one_mul] at s
  rw [Real.negMulLog];linarith

private theorem geom_tail (B n : ℕ) :
    ∑ k ∈ range n, (1/2:ℝ)^(B+k+1) ≤ (1/2:ℝ)^B := by
  have eq : ∑ k ∈ range n, (1/2:ℝ)^(B+k+1) = (1/2:ℝ)^B-(1/2:ℝ)^(B+n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,Nat.add_succ,pow_succ];ring
  rw [eq];linarith [pow_nonneg (by norm_num : (0:ℝ)≤1/2) (B+n)]

/-- Tail bound using the geometric reference 2^(-k-1), exact normalization
and the exact first moment. The argument applies to every finite count law. -/
theorem upper_of_mean {B N : ℕ} (hB : B≤N) (f : ℕ→ℝ) (hf : ∀ k,0≤f k) (lam : ℝ)
    (mom : ∑ k ∈ range N,((k:ℝ)+1)*f k=lam+1) : entropyPrefix N f ≤ upper B lam f := by
  let n := N-B
  have eq : B+n=N := Nat.add_sub_of_le hB
  have single (k : ℕ) : Real.negMulLog (f k) ≤ Real.log 2 * (((k:ℝ)+1)*f k)+(1/2:ℝ)^(k+1) := by
    have g := gibbs (f k) ((1/2:ℝ)^(k+1)) (hf _) (by positivity)
    rw [Real.log_pow, one_div, Real.log_inv] at g
    push_cast at g
    linarith
  have bound := sum_le_sum (s:=range n) (fun k _ => single (B+k))
  rw [sum_add_distrib,←mul_sum] at bound
  have moment := mom
  rw [←eq,sum_range_add] at moment
  unfold entropyPrefix upper
  apply (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  rw [←eq,sum_range_add]
  linarith [geom_tail B n,congrArg (Real.log 2*·) moment]

/-- All sufficiently large binomials have nonnegative masses, normalized
first moment λ, and admit the geometric-tail entropy bound. -/
theorem bin_upper {lam : ℝ} (hl : 0≤lam) (B : ℕ) : ∀ᶠ M : ℕ in atTop,
    entropyPrefix (M+1) (b lam M) ≤ upper B lam (b lam M) := by
  obtain ⟨L,lt⟩ := exists_nat_gt lam
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop L,eventually_gt_atTop (0:ℕ)] with M hB hL hM
  have pos : (0:ℝ)<M := Nat.cast_pos.mpr hM
  have r : 0≤lam/M := div_nonneg hl pos.le
  have d : 0≤1-lam/M := sub_nonneg.mpr ((div_le_one pos).mpr (lt.le.trans (by exact_mod_cast hL)))
  apply upper_of_mean (hB.trans (Nat.le_succ _)) _ (fun k => atom_nonneg _ _ d r M k)
  have sum1 := sum_atom (1-lam/M) (lam/M) (by ring) M
  have mean := sum_bin_test (1-lam/M) (lam/M) M (fun k => (k:ℝ))
  rw [BDC.Fair.mean_survivor_count _ _ (by ring)] at mean
  change (∑ k ∈ range (M+1), ((k:ℝ)+1)*binMass _ _ M k) = lam+1
  simp only [add_mul,one_mul,sum_add_distrib,sum1]
  rw [show (∑ k ∈ range (M+1), (k:ℝ)*binMass _ _ M k)=M*(lam/M) by simpa only [mul_comm] using mean]
  field_simp

theorem upper_limit (B : ℕ) (lam : ℝ) :
    Tendsto (fun M => upper B lam (b lam M)) atTop (𝓝 (upper B lam (pois lam))) := by
  unfold upper
  apply Tendsto.div_const
  apply Tendsto.add _ tendsto_const_nhds
  apply Tendsto.add
  · exact tendsto_finsetSum _ (fun k _ => Real.continuous_negMulLog.continuousAt.tendsto.comp (point_limit lam k))
  · apply Tendsto.const_mul
    exact tendsto_const_nhds.sub (tendsto_finsetSum _ (fun k _ => (point_limit lam k).const_mul _))

theorem prefix_limit {f : ℕ→ℕ→ℝ} {g : ℕ→ℝ} (h : ∀ k,Tendsto (fun M => f M k) atTop (𝓝 (g k))) (B : ℕ) :
    Tendsto (fun M => entropyPrefix B (f M)) atTop (𝓝 (entropyPrefix B g)) := by
  unfold entropyPrefix
  exact (tendsto_finsetSum _ (fun k _ => Real.continuous_negMulLog.continuousAt.tendsto.comp (h k))).div_const _

theorem mix_limit {I : Type*} [Fintype I] (w lam : I→ℝ) (k : ℕ) :
    Tendsto (fun M => mix w (fun i => b (lam i) M) k) atTop (𝓝 (mix w (fun i => pois (lam i)) k)) :=
  tendsto_finsetSum _ (fun i _ => (point_limit (lam i) k).const_mul _)

theorem pos_limit {f : ℕ→ℕ→ℝ} {g : ℕ→ℝ} (h : ∀ k,Tendsto (fun M => f M k) atTop (𝓝 (g k))) (hg : g 0≠1) (k : ℕ) :
    Tendsto (fun M => positivePart (f M) k) atTop (𝓝 (positivePart g k)) := by
  by_cases z : k=0
  · simp [positivePart,z]
  · simpa only [positivePart,if_neg z,Pi.div_def,Pi.sub_def] using (h k).div (tendsto_const_nhds.sub (h 0)) (sub_ne_zero.mpr hg.symm)

theorem conv_limit {f : ℕ→ℕ→ℝ} {g : ℕ→ℝ} (h : ∀ k,Tendsto (fun M => f M k) atTop (𝓝 (g k))) (k : ℕ) :
    Tendsto (fun M => convolution (f M) k) atTop (𝓝 (convolution g k)) :=
  tendsto_finsetSum _ (fun t _ => (h t).mul (h (k-t)))

open BDC.AlternatingEntropy

private theorem prefix_mono {B N : ℕ} (le : B≤N) (f : ℕ→ℝ) (nn : ∀ k,0≤f k) (ub : ∀ k,f k≤1) :
    entropyPrefix B f ≤ entropyPrefix N f := by
  apply (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  exact sum_le_sum_of_subset_of_nonneg (range_mono le) (fun k _ _ => Real.negMulLog_nonneg (nn k) (ub k))

private theorem prefix_finite {B N : ℕ} (le : B≤N) (f : ℕ→ℝ) (g : Fin N→ℝ) (nn : ∀ k,0≤g k) (gt : ∑ k,g k=1)
    (eq : ∀ k (hk : k<B),g ⟨k,hk.trans_le le⟩=f k) : entropyPrefix B f ≤ entropy g := by
  let extend (k : ℕ) := if h : k<N then g ⟨k,h⟩ else 0
  have en (k : ℕ) : 0≤extend k := by unfold extend;split <;> first | exact nn _ | exact le_rfl
  have ub (k : ℕ) : extend k≤1 := by
    unfold extend;split
    · rw [←gt];apply single_le_sum (fun j _ => nn j) (mem_univ _)
    · norm_num
  have H := prefix_mono le extend en ub
  have small : entropyPrefix B f=entropyPrefix B extend := by
    unfold entropyPrefix;congr 1;apply sum_congr rfl;intro k hk
    have hb := mem_range.mp hk
    rw [←eq k hb];simp only [extend,dif_pos (hb.trans_le le)]
  rw [small];apply H.trans_eq
  unfold entropy entropyPrefix
  rw [←Fin.sum_univ_eq_sum_range (fun k => Real.negMulLog (extend k))]
  simp [extend]

private theorem pos_H1 {M : ℕ} (f : ℕ→ℝ) : H1 (fun k : Fin (M+1) => f k.val)=entropyPrefix (M+1) (positivePart f) := by
  unfold H1 entropy entropyPrefix
  rw [sum_range_succ']
  simp only [positivePart,if_true,Real.negMulLog_zero,add_zero,Nat.succ_ne_zero,if_false]
  rw [←Fin.sum_univ_eq_sum_range];rfl

private theorem conv_coord {M k : ℕ} (le : k≤M) (f : ℕ→ℝ) :
    Subadditivity.push (@sumIndex M) (fun ij => positiveLaw (fun v => f v.val) ij.1 * positiveLaw (fun v => f v.val) ij.2)
      ⟨k,by omega⟩ = convolution (positivePart f) k := by
  classical
  let t := positivePart f
  have tz : t 0=0 := by simp [t,positivePart]
  have shifts (i : Fin M) : positiveLaw (fun v => f v.val) i=t (i.val+1) := by simp [positiveLaw,t,positivePart]
  have inner (i : Fin M) : (∑ j : Fin M,if sumIndex (i,j)=⟨k,by omega⟩ then
      positiveLaw (fun v => f v.val) i * positiveLaw (fun v => f v.val) j else 0) = t (i.val+1)*t (k-(i.val+1)) := by
    by_cases h : i.val+1<k
    · let j0 : Fin M := ⟨k-(i.val+1)-1,by omega⟩
      have iff (j : Fin M) : sumIndex (i,j)=⟨k,by omega⟩ ↔ j=j0 := by
        simp only [Fin.ext_iff,sumIndex,j0];omega
      simp_rw [iff];rw [Finset.sum_ite_eq' Finset.univ j0,if_pos (mem_univ _),shifts,shifts]
      congr 2;dsimp [j0];omega
    · have off (j : Fin M) : sumIndex (i,j)≠⟨k,by omega⟩ := by
        simp only [ne_eq,Fin.ext_iff,sumIndex];omega
      simp only [if_neg (off _),sum_const_zero,show k-(i.val+1)=0 by omega,tz,mul_zero]
  rw [Subadditivity.push,Fintype.sum_prod_type]
  rw [show (∑ i : Fin M,∑ j : Fin M,if sumIndex (i,j) = ⟨k,by omega⟩ then _ else 0)=
      ∑ i : Fin M,t (i.val+1)*t (k-(i.val+1)) from sum_congr rfl (fun i _ => inner i)]
  rw [Fin.sum_univ_eq_sum_range (fun i => t (i+1)*t (k-(i+1)))]
  have full : (∑ i ∈ range (M+1),t i*t (k-i))=∑ i ∈ range M,t (i+1)*t (k-(i+1)) := by
    rw [sum_range_succ'];simp [tz]
  rw [←full,convolution]
  apply (sum_subset_zero_on_sdiff (range_mono (Nat.succ_le_succ le)) _ (fun _ _ => rfl)).symm
  intro i hi
  have gt := (mem_sdiff.mp hi).2
  simp only [mem_range] at gt
  have z : k-i=0 := by omega
  simp [z,tz,t]

theorem lower_bounds {M B : ℕ} (cut : B≤M) (f : ℕ→ℝ)
    (nn : ∀ k,0≤f k) (total : ∑ k : Fin (M+1),f k.val=1) (q : f 0<1) :
    let z := fun k : Fin (M+1) => f k.val
    entropyPrefix B (positivePart f) ≤ H1 z ∧ entropyPrefix B (convolution (positivePart f)) ≤ H2 z := by
  let z := fun k : Fin (M+1) => f k.val
  have ez := positiveLaw_total z total q
  have nz := positiveLaw_nn z (fun k => nn k.val) q
  let g := Subadditivity.push (@sumIndex M) (fun ij => positiveLaw z ij.1*positiveLaw z ij.2)
  have ng (k) : 0≤g k := by
    apply sum_nonneg;intro ij _;split <;> first | exact mul_nonneg (nz _) (nz _) | exact le_rfl
  have eg : ∑ k,g k=1 := by simp only [g,Subadditivity.sum_push,Fintype.sum_prod_type,←mul_sum,ez,mul_one]
  constructor
  · rw [pos_H1]
    let ex (k : ℕ) := if h : k<M+1 then positivePart f k else 0
    have ne (k : ℕ) : 0≤ex k := by unfold ex;split <;> first | exact le_rfl | unfold positivePart;split <;> first | exact le_rfl | exact div_nonneg (nn _) (sub_pos.mpr q).le
    have ub (k : ℕ) : ex k≤1 := by
      by_cases zero : k=0
      · simp [ex,zero,positivePart]
      by_cases small : k<M+1
      · let j : Fin M := ⟨k-1,by omega⟩
        have e : ex k=positiveLaw z j := by
          rw [show ex k=positivePart f k by unfold ex;rw [dif_pos small]]
          simp [positivePart,zero,positiveLaw,z,j,show k-1+1=k by omega]
        rw [e,←ez];exact single_le_sum (fun i _ => nz i) (mem_univ j)
      · unfold ex;rw [dif_neg small];norm_num
    have hp := prefix_mono (cut.trans (Nat.le_succ _)) ex ne ub
    have eq (n : ℕ) (hn : n≤M+1) : entropyPrefix n ex=entropyPrefix n (positivePart f) := by
      unfold entropyPrefix;congr 1;apply sum_congr rfl;intro k hk;simp only [ex,dif_pos ((mem_range.mp hk).trans_le hn)]
    rwa [eq B (cut.trans (Nat.le_succ _)),eq (M+1) le_rfl] at hp
  · apply prefix_finite (N:=2*M+1) (by omega) _ g ng eg
    intro k hk;exact conv_coord ((le_of_lt hk).trans cut) f

/-- The nonnegative coefficients for one surviving run and the sum of two
independent surviving runs in the finite-run output entropy bound. -/
def burn (q x y : ℝ) := (1-q)^2*(1+q^2)*(x+q*(1-q)*(1+q^2)*(y-x))

variable {I : Type*} [Fintype I]

def witness (B : ℕ) (w lam : I→ℝ) : ℝ :=
  let f := mix w (fun i => pois (lam i))
  let t := positivePart f
  burn (f 0) (entropyPrefix B t) (entropyPrefix B (convolution t)) - ∑ i,w i*upper B (lam i) (pois (lam i))

private theorem burn_mono {q a b A B : ℝ} (p : 0≤q) (u : q≤1) (ha : a≤A) (hb : b≤B) : burn q a b ≤ burn q A B := by
  let l := q*(1-q)*(1+q^2)
  have t : 0≤q*(1-q) := mul_nonneg p (sub_nonneg.mpr u)
  have l0 : 0≤l := mul_nonneg t (by positivity)
  have l1 : l≤1 := by
    have bound : q*(1-q)≤1/4 := by nlinarith [sq_nonneg (q-1/2)]
    have two : 1+q^2≤2 := by nlinarith [mul_self_le_mul_self p u]
    exact (mul_le_mul bound two (by positivity) (by norm_num)).trans (by norm_num)
  unfold burn
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change a+l*(b-a)≤A+l*(B-A)
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr l1),mul_le_mul_of_nonneg_left hb l0]

private theorem burn_limit {Q X Y : ℕ→ℝ} {q x y : ℝ} (hq : Tendsto Q atTop (𝓝 q))
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun n => burn (Q n) (X n) (Y n)) atTop (𝓝 (burn q x y)) := by
  unfold burn
  have d := (tendsto_const_nhds (x:=(1:ℝ))).sub hq
  have t := (tendsto_const_nhds (x:=(1:ℝ))).add (hq.pow 2)
  exact ((d.pow 2).mul t).mul (hx.add ((((hq.mul d).mul t).mul (hy.sub hx))))

/-- The only capacity premise here is the explicit finite-binomial channel
inequality, uniformly for large M. The displayed limit uses B finite terms.
Every probability, mean, and truncation correction is specified. -/
theorem capacity_bound (B : ℕ) (w lam : I→ℝ) (nn : ∀ i,0≤w i) (total : ∑ i,w i=1) (lp : ∀ i,0<lam i) (d : ℝ)
    (finite : ∀ᶠ M : ℕ in atTop,
      let z := fun k : Fin (M+1) => mix w (fun i => b (lam i) M) k.val
      burn (z 0) (H1 z) (H2 z) - ∑ i, w i*entropy (fun k : Fin (M+1) => b (lam i) M k.val) ≤
        BDC.Rate.capacity d*(∑ i,w i*lam i)/(1-d)) :
    witness B w lam ≤ BDC.Rate.capacity d*(∑ i,w i*lam i)/(1-d) := by
  let f (M : ℕ) := mix w (fun i => b (lam i) M)
  let g := mix w (fun i => pois (lam i))
  have lim (k : ℕ) : Tendsto (fun M => f M k) atTop (𝓝 (g k)) := mix_limit w lam k
  have ppos : ∃ i, 0<w i := by
    by_contra! h
    have e : ∑ i,w i=0 := sum_eq_zero fun i _ => le_antisymm (h i) (nn i)
    linarith
  have g0 : g 0<1 := by
    rw [← total]
    apply sum_lt_sum
    · intro i _
      have lo : Real.exp (-lam i) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (lp i).le)
      simpa only [pois,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one,mul_one] using mul_le_mul_of_nonneg_left lo (nn i)
    · obtain ⟨i,hi⟩ := ppos
      refine ⟨i,mem_univ _,?_⟩
      have lo : Real.exp (-lam i) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (lp i))
      simpa only [pois,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one,mul_one] using mul_lt_mul_of_pos_left lo hi
  have pLim := pos_limit lim g0.ne
  have bLim := burn_limit (lim 0) (prefix_limit pLim B) (prefix_limit (conv_limit pLim) B)
  have eLim := tendsto_finsetSum univ (fun i _ => (upper_limit B (lam i)).const_mul (w i))
  apply le_of_tendsto (bLim.sub eLim)
  have masses : ∀ᶠ M : ℕ in atTop, ∀ i, ∀ k,0≤b (lam i) M k := by
    apply Filter.eventually_all.mpr;intro i
    obtain ⟨L,hL⟩ := exists_nat_gt (lam i)
    filter_upwards [eventually_ge_atTop L,eventually_gt_atTop (0:ℕ)] with M hM hpos
    have pos : (0:ℝ)<M := Nat.cast_pos.mpr hpos
    exact fun k => atom_nonneg _ _ (sub_nonneg.mpr ((div_le_one pos).mpr (hL.le.trans (by exact_mod_cast hM)))) (div_nonneg (lp i).le pos.le) M k
  filter_upwards [finite,eventually_ge_atTop B,masses,(lim 0).eventually (gt_mem_nhds g0),
    Filter.eventually_all.mpr (fun i => bin_upper (lp i).le B)] with M cap cut mnn qlt cost
  let z := fun k : Fin (M+1) => f M k.val
  have nz (k : ℕ) : 0≤f M k := sum_nonneg (fun i _ => mul_nonneg (nn i) (mnn i k))
  have ztot : ∑ k : Fin (M+1),f M k.val=1 := by
    change (∑ k : Fin (M+1),∑ i,w i*b (lam i) M k.val)=1
    rw [sum_comm]
    have all (i : I) : ∑ k : Fin (M+1),b (lam i) M k.val=1 := by
      rw [Fin.sum_univ_eq_sum_range (b (lam i) M)];exact sum_atom _ _ (by ring) _
    simpa only [←mul_sum,all,mul_one] using total
  have hs := lower_bounds cut (f M) nz ztot qlt
  have less := burn_mono (nz 0) qlt.le hs.1 hs.2
  have ec : ∑ i, w i*entropy (fun k : Fin (M+1) => b (lam i) M k.val) ≤
      ∑ i, w i*upper B (lam i) (b (lam i) M) := by
    apply sum_le_sum;intro i _;apply mul_le_mul_of_nonneg_left _ (nn i)
    unfold entropy
    rw [Fin.sum_univ_eq_sum_range (fun k => Real.negMulLog (b (lam i) M k))];exact cost i
  exact (sub_le_sub less ec).trans cap

end
end BDC.PoissonEntropyLimit
