import BDC.NumeralCapacity
import BDC.AlternatingRuns
import BDC.RunCode

/-! Independent labels choose a binomial length for each alternating raw
run. Actual deletion of that raw word thins each count, then erases all
segment marks. -/
namespace BDC.NumeralRuns
open BDC.Channel BDC.Information BDC.RowSplit BDC.Subadditivity BDC.NumeralCapacity
open BDC.EntropyMaps BDC.Rate Finset
open BDC.AlternatingRuns (Counts)
open scoped Classical
noncomputable section

def bin (M : ℕ) (s : ℝ) (j : Fin (M+1)) := binMass (1-s) s M j.val

def independent {n : ℕ} {I : Type} (p : Fin n→I→ℝ) (a : Fin n→I) := ∏ t,p t (a t)

def iid {I : Type} (n : ℕ) (p : I→ℝ) := independent (fun _ : Fin n=>p)

theorem indep_total {n : ℕ} {I : Type} [Fintype I] (p : Fin n→I→ℝ) (pt : ∀ t,∑ i,p t i=1) :
    ∑ a,independent p a=1 := by simp only [independent,←Fintype.prod_sum,pt,prod_const_one]

theorem indep_nonneg {n : ℕ} {I : Type} (p : Fin n→I→ℝ) (pn : ∀ t i,0≤p t i) (a : Fin n→I) :
    0 ≤ independent p a := prod_nonneg (fun _ _=>pn ..)

private theorem sum_cons {n : ℕ} {I : Type} [Fintype I] (p : Fin (n+1)→I→ℝ) (f : (Fin (n+1)→I)→ℝ) :
    ∑ a,independent p a*f a = ∑ i,p 0 i*∑ b,independent (fun t=>p t.succ) b*f (Fin.cons i b) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1)=>I)
  rw [←e.sum_comp (fun a=>independent p a*f a),Fintype.sum_prod_type]
  simp only [e,Fin.consEquiv_apply,independent,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc,mul_sum]
  rfl

theorem indep_add {n : ℕ} {I : Type} [Fintype I] (p : Fin n→I→ℝ) (pt : ∀ t,∑ i,p t i=1) (f : Fin n→I→ℝ) :
    ∑ a,independent p a*(∑ t,f t (a t)) = ∑ t,∑ i,p t i*f t i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_cons,Fin.sum_univ_succ]
    have se (i : I) (b : Fin n→I) : (∑t,f t ((Fin.cons i b : Fin (n+1)→I) t))=f 0 i +∑ t,f t.succ (b t) := by rw [Fin.sum_univ_succ];rfl
    simp only [se,
      mul_add,sum_add_distrib,←sum_mul,indep_total _ (fun t=>pt t.succ),one_mul]
    rw [ih _ (fun t=>pt t.succ)]
    simp only [←sum_mul,pt,one_mul]

theorem indep_entropy {n : ℕ} {I : Type} [Fintype I] (p : Fin n→I→ℝ) (pt : ∀ t,∑ i,p t i=1) :
    entropy (independent p)=∑ t,entropy (p t) := by
  induction n with
  | zero => simp [entropy,independent]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1)=>I)
    have h := entropy_product (p 0) (independent (fun t=>p t.succ)) (pt 0) (indep_total _ (fun t=>pt t.succ))
    rw [Fin.sum_univ_succ,←ih _ (fun t=>pt t.succ),←h]
    unfold entropy
    rw [←e.sum_comp (fun a=>Real.negMulLog (independent p a))]
    simp only [e,Fin.consEquiv_apply,independent,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem indep_mix {n : ℕ} {I J : Type} [Fintype I] (p : I→ℝ) (K : I→J→ℝ) :
    mix (iid n p) (fun a=>independent (fun t=>K (a t))) = iid n (mix p K) := by
  funext z;simp only [mix,iid,independent,←prod_mul_distrib]
  exact (Fintype.prod_sum (fun (t : Fin n) i => p i*K i (z t))).symm

theorem thin_count (s r : ℝ) (n : ℕ) (f : ℕ→ℝ) :
    countExpect (1-s) s n (fun j=>countExpect (1-r) r j f) =
      countExpect (1-s*r) (s*r) n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [countExpect]
    rw [countExpect_linear (1-s) s (1-r) r n _ _,ih f,ih (fun k=>f (k+1))]
    ring

private theorem thin_one (s d : ℝ) (M : ℕ) (f : ℕ→ℝ) :
    ∑ j : Fin (M+1),bin M s j*countExpect d (1-d) j.val f =
      ∑ j : Fin (M+1),bin M (s*(1-d)) j*f j.val := by
  unfold bin
  rw [bin_sum s M (fun j=>countExpect d (1-d) j f),bin_sum,←thin_count,show 1-(1-d)=d by ring]

/-- Every finite observable sees the same trace in the true deletion
experiment as in the independently thinned-count construction. -/
theorem thin_runs {n M : ℕ} (d : ℝ) (s : Fin n→ℝ) (b : Bool) (f : Word→ℝ) :
    ∑ a : Counts n M,independent (fun t=>bin M (s t)) a*
      expect d (1-d) (AlternatingRuns.word b a) f =
    ∑ z : Counts n M,independent (fun t=>bin M (s t*(1-d))) z * f (AlternatingRuns.word b z) := by
  induction n generalizing b f with
  | zero => simp [independent,Channel.expect]
  | succ n ih =>
    rw [sum_cons,sum_cons]
    let w := independent (fun t : Fin n=>bin M (s t.succ))
    let g (a : Counts n M) (l : ℕ) := expect d (1-d) (AlternatingRuns.word (!b) a) (fun v => f (List.replicate l b++v))
    have step (i : Fin (M+1)) (a : Counts n M) :
        expect d (1-d) (AlternatingRuns.word b (Fin.cons i a)) f = countExpect d (1-d) i.val (g a) := by
      rw [AlternatingRuns.word_cons,expect_append,RunCode.counts_replicate]
    simp only [step]
    conv_rhs => simp only [AlternatingRuns.word_cons]
    calc
      _ = ∑ a,w a *∑ i : Fin (M+1),bin M (s 0) i*countExpect d (1-d) i.val (g a) := by
        simp only [w,mul_sum,mul_left_comm];rw [sum_comm]
      _ = ∑ i : Fin (M+1),bin M (s 0*(1-d)) i*∑ a,w a*g a i.val := by
        simp_rw [thin_one]
        simp only [mul_sum,mul_left_comm];rw [sum_comm]
      _ = _ := sum_congr rfl fun i _ => congrArg (bin M (s 0*(1-d)) i*·)
        (ih (fun t=>s t.succ) (!b) (fun y=>f (List.replicate i.val b++y)))

private theorem rawCode {n M : ℕ} (a : Counts n M) :
    (AlternatingRuns.observed a).length ≤ n*M := AlternatingRuns.observed_length_le a

def trial {n M : ℕ} (s : Fin n→ℝ) (u : Dyn (n*M)) :=
  push (fun a : Counts n M => fromWord (AlternatingRuns.observed a) (rawCode a))
    (independent (fun t=>bin M (s t))) u

theorem actual_row {n M : ℕ} (d : ℝ) (s : Fin n→ℝ) :
    mix (trial (M:=M) s) (rowN d (n*M)) =
    push AlternatingRuns.encoded (independent (fun t=>bin M (s t*(1-d)))) := by
  funext y
  unfold mix trial
  rw [weighted]
  have e (a : Counts n M) : rowN d _ (fromWord (AlternatingRuns.observed a) (rawCode a)) y =
      expect d (1-d) (AlternatingRuns.observed a) (fun v => if v = BDC.Subadditivity.word (n*M) y then 1 else 0) := by
    simp [rowN,fromWord,List.ofFn_get,row]
  simp only [e]
  rw [show AlternatingRuns.observed = (AlternatingRuns.word false : Counts n M→Word) from rfl,thin_runs]
  unfold push
  apply sum_congr rfl
  intro a _
  have enc : AlternatingRuns.encoded a=y ↔ AlternatingRuns.observed a=BDC.Subadditivity.word (n*M) y :=
    ⟨fun h=>by rw [←h,AlternatingRuns.decode],fun h=>by rw [AlternatingRuns.encoded,h,encode_word]⟩
  simp only [enc,AlternatingRuns.observed,mul_ite,mul_one,mul_zero]

theorem bin_mean (s : ℝ) (M : ℕ) : ∑ j : Fin (M+1),bin M s j*(j.val:ℝ)=M*s :=
  (bin_sum s M (fun j=>(j:ℝ))).trans (Fair.mean_survivor_count _ _ (by ring) _)

theorem mean_length {n M : ℕ} (s : Fin n→ℝ) :
    ∑ u, trial (M:=M) s u*(u.1.val:ℝ) = ∑ t,(M:ℝ)*s t := by
  unfold trial
  rw [weighted]
  simp only [fromWord,AlternatingRuns.observed_length,Nat.cast_sum]
  exact (indep_add _ (fun t=>bin_total (s t) M) (fun _ j=>(j.val:ℝ))).trans
    (sum_congr rfl fun t _ => bin_mean _ _)

def channel {I : Type} {n : ℕ} (M : ℕ) (d : ℝ) (s : I→ℝ) (a : Fin n→I) :=
  mix (trial (M:=M) (fun t=>s (a t))) (rowN d (n*M))

def law {I : Type} [Fintype I] (p : I→ℝ) (M : ℕ) (rate : I→ℝ) :=
  mix p (fun i=>bin M (rate i))

/-- The measured label/trace mutual information is sandwiched between a
bound that uses only the unmarked output entropy and the expected true
input length times capacity, plus a logarithmic finite-block overhead. -/
theorem finite {I : Type} [Fintype I] {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (p : I→ℝ)
    (pn : ∀ i,0≤p i) (pt : ∑ i,p i=1) (n M : ℕ) (s : I→ℝ)
    (sn : ∀i,0≤s i) (st : ∀i,s i≤1) :
    let q := law p M (fun i=>s i*(1-d))
    let H := entropy (push AlternatingRuns.encoded (iid n q))
    let Ixy := infoBits (iid n p) (channel M d s)
    H - (n:ℝ)*(∑i,p i*entropy (bin M (s i*(1-d)))) ≤ Ixy ∧
    Ixy ≤ capacity d*((n:ℝ)*∑i,p i*((M:ℝ)*s i)) + 2*bits (n*M+1:ℝ) := by
  let V (a : Fin n→I) := trial (M:=M) (fun t=>s (a t))
  let C (a : Fin n→I) := independent (fun t=>bin M (s (a t)*(1-d)))
  let q := law p M (fun i=>s i*(1-d))
  have p0 := indep_nonneg (fun _ : Fin n=>p) (fun _=>pn)
  have p1 := indep_total (fun _ : Fin n=>p) (fun _=>pt)
  have b0 i j : 0≤bin M (s i) j := AntiConcentration.atom_nonneg _ _ (sub_nonneg.mpr (st i)) (sn i) _ _
  have bc i j : 0≤bin M (s i*(1-d)) j := AntiConcentration.atom_nonneg _ _
    (sub_nonneg.mpr (mul_le_one₀ (st i) (sub_nonneg.mpr hd1) (by linarith))) (mul_nonneg (sn i) (sub_nonneg.mpr hd1)) _ _
  have vn (a : Fin n→I) u : 0≤V a u :=
    sum_nonneg (fun z _ => by split;exact indep_nonneg _ (fun t=>b0 (a t)) z;exact le_rfl)
  have vt (a : Fin n→I) : ∑u,V a u=1 := (sum_push ..).trans (indep_total _ (fun t=>bin_total (s (a t)) M))
  have eq (a : Fin n→I) : channel M d s a=push AlternatingRuns.encoded (C a) := actual_row d (fun t=>s (a t))
  have out : mix (iid n p) (channel M d s) = push AlternatingRuns.encoded (iid n q) := by
    rw [show channel M d s = (fun a : Fin n→I => push AlternatingRuns.encoded (C a)) from funext eq,push_mix]
    exact congrArg (push AlternatingRuns.encoded) (indep_mix p (fun i=>bin M (s i*(1-d))))
  have cond (a : Fin n→I) : entropy (channel M d s a) ≤ ∑ t,entropy (bin M (s (a t)*(1-d))) := by
    rw [eq]
    exact (entropy_image _ (indep_nonneg _ (fun t=>bc (a t))) _).trans_eq
      (indep_entropy (fun t=>bin M (s (a t)*(1-d))) (fun t=>bin_total _ _))
  have mean : (∑ u,mix (iid n p) V u*(u.1.val:ℝ))= (n:ℝ)*∑i,p i*((M:ℝ)*s i) := by
    unfold mix; simp only [sum_mul];rw [sum_comm]
    simp only [mul_assoc,←mul_sum,V,mean_length]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,iid] using
      indep_add (fun _ : Fin n=>p) (fun _=>pt) (fun _ i=>(M:ℝ)*s i)
  have average := sum_le_sum (s:=univ) (fun a _=>mul_le_mul_of_nonneg_left (cond a) (p0 a))
  have cn := indep_add (fun _ : Fin n=>p) (fun _=>pt) (fun _ i=>entropy (bin M (s i*(1-d))))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at cn
  rw [cn] at average
  dsimp only
  constructor
  · rw [infoBits,out]
    exact sub_le_sub_left average _
  · have u := input_upper hd hd1 (n*M) (iid n p) p0 p1 V vn vt
    rw [mean,Nat.cast_mul] at u;exact u

theorem finite_lambda {I : Type} [Fintype I] {d : ℝ} (hd : 0≤d) (hd1 : d<1) (p : I→ℝ)
    (pn : ∀ i,0≤p i) (pt : ∑ i,p i=1) (n M : ℕ) (hm : 0<M) (lam : I→ℝ)
    (ln : ∀i,0≤lam i) (budget : ∀i,lam i≤(1-d)*M) :
    entropy (push AlternatingRuns.encoded (iid n (law p M (fun i=>lam i/M)))) -
      (n:ℝ)*(∑i,p i*entropy (bin M (lam i/M))) ≤
    (n:ℝ)*(capacity d*(∑i,p i*lam i)/(1-d)) + 2*bits (n*M+1:ℝ) := by
  let s (i : I) := lam i/((1-d)*M)
  have hr : 0<1-d := sub_pos.mpr hd1
  have hp : (0:ℝ)<M := Nat.cast_pos.mpr hm
  have h := finite hd hd1.le p pn pt n M s (fun i=>div_nonneg (ln i) (mul_pos hr hp).le)
    (fun i=>(div_le_one (mul_pos hr hp)).mpr (budget i))
  have th (i) : s i*(1-d)=lam i/M := by dsimp [s];field_simp
  have raw (i) : (M:ℝ)*s i=lam i/(1-d) := by dsimp [s];field_simp
  have result := h.1.trans h.2
  simp only [th,raw,mul_div_assoc',←sum_div] at result
  exact result.trans_eq (by ring)

end
end BDC.NumeralRuns
