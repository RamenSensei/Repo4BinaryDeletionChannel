import BDC.CyclicMean
import BDC.Decoding
import BDC.Tiling

/-! TIT §IV, after Lemma 3. Endpoint losses and finite-phase comparison for
the genuine unmarked block mutual information, in bits. -/
namespace BDC.PhaseInformation
open BDC.Channel BDC.Information BDC.Rate BDC.RowSplit BDC.Subadditivity BDC.EntropyMaps
open BDC.CyclicGeometry BDC.Source BDC.ShiftAverage
open BDC.Cylinders (Stationary Family mass)
open Finset Filter
open scoped Topology
noncomputable section

private theorem positive_log : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem entropy_card {X : Type} [Fintype X] [Nonempty X] (q : X → ℝ)
    (nn : ∀ x,0≤q x) (total : ∑ x,q x=1) : entropy q ≤ bits (Fintype.card X) := by
  let c : ℝ := Fintype.card X
  have hc : 0<c := by dsimp [c];exact_mod_cast Fintype.card_pos
  have g := Decoding.gibbs_sub q (Decoding.uniform X) nn (fun x => (inv_pos.mpr hc).le) total
    (Decoding.uniform_total X).le (fun _ _ => inv_pos.mpr hc)
  simp only [divNat,term,Decoding.uniform,Real.log_inv,sub_neg_eq_add,mul_add,sum_add_distrib,←sum_mul,total,one_mul] at g
  apply div_le_div_of_nonneg_right _ positive_log.le
  simp only [Real.negMulLog,neg_mul,sum_neg_distrib];linarith

private theorem info_as_entropy {X Y : Type} [Fintype X] [Fintype Y] (p : X → ℝ) (K : X → Y → ℝ) :
    info p K = (entropy (mix p K) - ∑ x,p x*entropy (K x))*Real.log 2 := by
  have h (v : Y → ℝ) : divNat v (fun _ => 1) = -(entropy v * Real.log 2) := by
    simp [divNat,term,entropy,Real.negMulLog,positive_log.ne']
  have eq := to_reference p K (fun _ => 1)
  simp only [h,mul_neg,sum_neg_distrib,←mul_assoc,←sum_mul] at eq
  linarith

private theorem input_cap {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (p : X→ℝ) (K : X→Y→ℝ) (hp : ∀ x,0≤p x) (ht : ∑ x,p x=1)
    (hk : ∀ x y,0≤K x y) (kt : ∀ x,∑ y,K x y=1) :
    info p K ≤ Real.log (Fintype.card X) := by
  have one (x : X) (hx : 0<p x) : divNat (K x) (mix p K) ≤ - Real.log (p x) := by
    calc
      _ ≤ ∑ y,K x y * (-Real.log (p x)) := by
        apply sum_le_sum;intro y _
        rcases (hk x y).eq_or_lt with o|hy
        · simp [←o,term]
        · have e := Real.log_le_log (mul_pos hx hy) (single_le_sum (f:=fun a => p a*K a y)
            (fun a _ => mul_nonneg (hp a) (hk a y)) (mem_univ x))
          rw [Real.log_mul hx.ne' hy.ne'] at e
          apply mul_le_mul_of_nonneg_left _ hy.le
          change Real.log (K x y)-Real.log (∑ a,p a*K a y) ≤ _;linarith
      _ = _ := by rw [←sum_mul,kt,one_mul]
  have small : info p K ≤ ∑ x,Real.negMulLog (p x) := by
    apply sum_le_sum;intro x _
    rcases (hp x).eq_or_lt with z|hx
    · simp [←z,Real.negMulLog]
    · simpa only [Real.negMulLog,neg_mul,mul_neg] using mul_le_mul_of_nonneg_left (one x hx) hx.le
  have ub := (div_le_div_iff_of_pos_right positive_log).mp (entropy_card p hp ht)
  exact small.trans ub

private theorem reveal {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]
    [Nonempty T] [DecidableEq Z] (p : X→ℝ) (K : X→Y→ℝ) (hp : ∀ x,0≤p x)
    (pt : ∑ x,p x=1) (hk : ∀ x y,0≤K x y) (kt : ∀ x,∑ y,K x y=1)
    (f : Y→Z) (g : Y→T) (inj : Function.Injective (fun y => (f y,g y))) :
    info p K ≤ info p (fun x => push f (K x)) + Real.log (Fintype.card T) := by
  classical
  have mn (y) : 0≤mix p K y := sum_nonneg (fun x _ => mul_nonneg (hp x) (hk x y))
  have mt : ∑ y,mix p K y=1 := by unfold mix;rw [sum_comm];simp only [← mul_sum,kt,mul_one,pt]
  have gnn (y) : 0≤push g (mix p K) y := sum_nonneg (fun x _ => by split <;> first | exact mn _ | rfl)
  have eg := entropy_injective_pair (mix p K) mn mt f g inj
  have ub := entropy_card (push g (mix p K)) gnn ((sum_push g _).trans mt)
  have rows := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (entropy_image (K x) (hk x) f) (hp x))
  rw [info_as_entropy,info_as_entropy,push_mix]
  have er := mul_le_mul_of_nonneg_right (eg.trans (add_le_add le_rfl ub)) positive_log.le
  have rr := mul_le_mul_of_nonneg_right rows positive_log.le
  simp only [add_mul,bits,div_mul_cancel₀ _ positive_log.ne'] at er
  linarith

/-- An arbitrary input law, with arbitrary dependence across the split.
Hiding the count of the short added end costs at most log₂(j+1). -/
theorem ends {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {n m : ℕ} (p : InputLaw (n+m)) :
    let l := fun x : Raw n => ∑ y : Raw m, p.val (Fin.append x y)
    let r := fun y : Raw m => ∑ x : Raw n, p.val (Fin.append x y)
    (mutualInfoBits d (1-d) l - bits (m+1:ℝ) ≤ mutualInfoBits d (1-d) p.val ∧ mutualInfoBits d (1-d) p.val ≤ mutualInfoBits d (1-d) l + m) ∧
    (mutualInfoBits d (1-d) r - bits (n+1:ℝ) ≤ mutualInfoBits d (1-d) p.val ∧ mutualInfoBits d (1-d) p.val ≤ mutualInfoBits d (1-d) r + n) := by
  classical
  let e := Fin.appendEquiv (α:=Bool) n m
  let π := fun ab => p.val (e ab)
  let l := fun x : Raw n => ∑ y : Raw m,π (x,y)
  let r := fun y : Raw m => ∑ x : Raw n,π (x,y)
  let K := @Krow d (1-d) n
  let L := @Krow d (1-d) m
  let J := fun (ab : Raw n × Raw m) (yz : Out n × Out m) => K ab.1 yz.1 * L ab.2 yz.2
  have pn (x) : 0≤π x := p.property.1 _
  have pt : ∑ x,π x=1 := (e.sum_comp p.val).trans p.property.2
  have kn x y : 0≤K x y := row_nonneg _ _ hd (sub_nonneg.mpr hd1) _ _
  have ln x y : 0≤L x y := row_nonneg _ _ hd (sub_nonneg.mpr hd1) _ _
  have kt x : ∑ y,K x y=1 := Krow_total (by ring) x
  have lt x : ∑ y,L x y=1 := Krow_total (by ring) x
  have jn x yz : 0≤J x yz := mul_nonneg (kn ..) (ln ..)
  have jt x : ∑ yz,J x yz=1 := by simp only [J,Fintype.sum_prod_type,←mul_sum,lt,mul_one,kt]
  have proj1 (x) : push Prod.fst (J x)=K x.1 := by
    funext y;simp [push,J,Fintype.sum_prod_type,←mul_sum,lt]
  have proj2 (x) : push Prod.snd (J x)=L x.2 := by
    funext y;unfold push;rw [Fintype.sum_prod_type];simp [J,←sum_mul,kt]
  have fst : info π (fun ab => K ab.1)=info l K := by
    have mixeq : mix π (fun ab => K ab.1)=mix l K := by funext y;simp [mix,l,Fintype.sum_prod_type,sum_mul]
    simp only [info,mixeq,Fintype.sum_prod_type,l,sum_mul]
  have snd : info π (fun ab => L ab.2)=info r L := by
    have mixeq : mix π (fun ab => L ab.2)=mix r L := by
      funext y; simp only [mix,r,Fintype.sum_prod_type,sum_mul];rw [sum_comm]
    simp only [info,mixeq,Fintype.sum_prod_type,r,sum_mul];rw [sum_comm]
  have left := info_push π J Prod.fst pn jn
  have right := info_push π J Prod.snd pn jn
  simp only [proj1,fst,K,info_row] at left
  simp only [proj2,snd,L,info_row] at right
  have full : info π (fun x => push (join n m) (J x))=mutualInfoBits d (1-d) p.val*Real.log 2 := by
    have sep (x) : push (join n m) (J x)=Krow d (1-d) (e x) := (push_row d (1-d) _ _).symm
    have mixeq : mix π (fun x => Krow d (1-d) (e x)) = mix p.val (Krow d (1-d)) :=
      funext (fun z => e.sum_comp (fun a => p.val a*Krow d (1-d) a z))
    rw [←info_row]; simp only [sep,info,mixeq];exact e.sum_comp (fun a => p.val a*divNat (Krow d (1-d) a) (mix p.val (Krow d (1-d))))
  let f := join n m
  let g (yz : Out n × Out m) := (⟨(word m yz.2).length,Nat.lt_succ_of_le (word_len m _)⟩ : Fin (m+1))
  have ji : Function.Injective (fun z => (f z,g z)) := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ h
    have eh : f (a,b)=f (a',b') := congrArg Prod.fst h
    have ev := ((data_join a b _).mp eh).trans ((data_join a' b' _).mp rfl).symm
    have el : (word m b).length=(word m b').length := congrArg (fun q => (q.2:Fin (m+1)).val) h
    apply split_injective n m;apply Prod.ext eh
    have ve := congrArg List.length ev;simp only [List.length_append] at ve
    change (word n a).length=(word n a').length;omega
  have j1 : Function.Injective (fun z : Out n × Out m => (f z,IndependentBlocks.count z)) :=
    fun a b eq => split_injective n m (Prod.ext (congrArg (fun q : Out (n+m) × Fin (n+1) => q.1) eq) (congrArg (fun q => (q.2:Fin (n+1)).val) eq))
  have hidL := reveal π J pn pt jn jt f g ji
  have hidR := reveal π J pn pt jn jt f IndependentBlocks.count j1
  simp only [f,full,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hidL hidR
  have cap {k : ℕ} (u : Raw k → ℝ) (nn : ∀ x,0≤u x) (tot : ∑ x,u x=1) : mutualInfoBits d (1-d) u ≤ k := by
    have b := input_cap u (Krow d (1-d)) nn tot (fun _ _ => row_nonneg _ _ hd (sub_nonneg.mpr hd1) _ _) (Krow_total (by ring))
    simp only [info_row,Raw,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at b
    exact le_of_mul_le_mul_right b positive_log
  have lcap := cap l (fun x => sum_nonneg (fun _ _=>pn _)) (by simpa only [Fintype.sum_prod_type,l] using pt)
  have rcap := cap r (fun x => sum_nonneg (fun _ _=>pn _)) (by rw [show (∑ y,r y)=∑ x,l x from sum_comm];simpa only [Fintype.sum_prod_type,l] using pt)
  have both := block_append_le d (1-d) hd (sub_nonneg.mpr hd1) (by ring) p.val p.property.1 p.property.2
  change mutualInfoBits d (1-d) p.val ≤ mutualInfoBits d (1-d) l+mutualInfoBits d (1-d) r at both
  change (_ - _ ≤ _ ∧ _ ≤ _ + (m:ℝ)) ∧ (_ - _ ≤ _ ∧ _ ≤ _ + (n:ℝ))
  have pull {a u v : ℝ} (h : a*Real.log 2≤u*Real.log 2+Real.log v) : a-bits v≤u := by
    apply le_of_mul_le_mul_right _ positive_log
    rw [sub_mul,bits,div_mul_cancel₀ _ positive_log.ne'];linarith
  exact ⟨⟨pull (left.trans hidL),both.trans (add_le_add le_rfl rcap)⟩,⟨pull (right.trans hidR),both.trans ((add_le_add lcap le_rfl).trans_eq (add_comm ..))⟩⟩

private theorem mix_info {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
    (w : I → ℝ) (q : I → X → ℝ) (K : X → Y → ℝ) :
    info (mix w q) K = (∑ i,w i*info (q i) K) + info w (fun i => mix (q i) K) := by
  let Q := mix (mix w q) K
  have combine : mix w (fun i => mix (q i) K) = Q := by
    funext y;simp only [Q,mix,sum_mul,mul_sum,mul_assoc];rw [sum_comm]
  have rhs : (∑ i,w i * ∑ x,q i x*divNat (K x) Q) = info (mix w q) K := by
    unfold info
    change _ = ∑ x,(∑ i,w i*q i x)*divNat (K x) Q
    simp only [mul_sum,sum_mul,mul_assoc];rw [sum_comm]
  rw [←rhs,info,combine,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [←mul_add,to_reference]

/-- The probability identities for a uniform cyclic phase decomposition.
No mixing, positivity of the rate, or separation bounds occur here. -/
structure PhaseLaw (P : Family) where
  h : ℕ
  positive : 0 < h
  phases : Fin h → Family
  consistent : ∀ i, OneSided (mass (phases i))
  move : ∀ i w, shiftOp (mass (phases i)) w =
    mass (phases ⟨(i.val+1)%h,Nat.mod_lt _ positive⟩) w
  average : ∀ w, mass P w = (∑ i, mass (phases i) w) / h

namespace PhaseLaw

def ofSystem {P : Family} (S : System P) : PhaseLaw P :=
  ⟨S.h,S.positive,S.phases,S.consistent,S.move,S.average⟩

def advance {P : Family} (S : PhaseLaw P) (i : Fin S.h) (n : ℕ) : Fin S.h :=
  ⟨(i.val+n)%S.h,Nat.mod_lt _ S.positive⟩

theorem stationary {P : Family} (S : PhaseLaw P) : Stationary P := by
  let : NeZero S.h := ⟨S.positive.ne'⟩
  have nz : (S.h:ℝ) ≠ 0 := by exact_mod_cast S.positive.ne'
  refine ⟨?_,?_,?_⟩
  · rw [S.average]
    simp [fun i => (S.consistent i).1,nz]
  · intro w
    simp only [S.average,←add_div,←sum_add_distrib,←shift_apply,S.move]
    congr 1
    let shift : Equiv.Perm (Fin S.h) := Equiv.addRight 1
    have e (i : Fin S.h) : shift i = ⟨(i.val+1)%S.h,Nat.mod_lt _ S.positive⟩ := by
      apply Fin.ext
      simp [shift,Fin.val_add,Nat.add_mod_mod]
    simpa only [e] using (Equiv.sum_comp shift (fun i => mass (S.phases i) w)).symm
  · intro w
    simp only [S.average,←add_div,←sum_add_distrib]
    apply congrArg (· / (S.h:ℝ))
    exact sum_congr rfl fun i _ => (S.consistent i).2.2 w

theorem alias_prefix {P : Family} (S : PhaseLaw P) (i : Fin S.h) (n : ℕ) (u : Word) :
    ∑ x : Raw n, mass (S.phases i) (List.ofFn x++u) = mass (S.phases (S.advance i n)) u := by
  rw [BDC.Sliding.shift_prefix]
  have sh (i : Fin S.h) (k : ℕ) : shiftBy k (mass (S.phases i))=mass (S.phases (S.advance i k)) := by
    induction k with
    | zero => have ei : S.advance i 0=i := Fin.ext (by simp [advance,Nat.mod_eq_of_lt i.isLt])
              rw [ei]; rfl
    | succ k ih =>
      change shiftOp (shiftBy k (mass (S.phases i)))=_
      rw [ih]
      funext w
      rw [S.move]
      congr 2
      apply Fin.ext
      simp only [advance,Nat.mod_add_mod,Nat.add_assoc]
  rw [sh]

theorem phase_total {P : Family} (S : PhaseLaw P) (i : Fin S.h) (n : ℕ) :
    ∑ x, marginal (S.phases i) n x=1 := by
  simpa only [marginal,List.nil_append,(S.consistent i).1] using BDC.Sliding.suffix_total _ (S.consistent i) n []

end PhaseLaw

/-- At each raw length mixing the phases changes their average true mutual
information by a number between zero and log₂ of the phase count. -/
theorem mixture {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {P : Family} (S : PhaseLaw P) (n : ℕ) :
    let avg := (∑ i,blockInfo d (S.phases i) n)/S.h
    avg ≤ blockInfo d P n ∧ blockInfo d P n ≤ avg + bits S.h := by
  let : Nonempty (Fin S.h) := ⟨⟨0,S.positive⟩⟩
  let w (_ : Fin S.h) := (S.h:ℝ)⁻¹
  let q (i : Fin S.h) := marginal (S.phases i) n
  let K := @Krow d (1-d) n
  have hi : 0<(S.h:ℝ) := Nat.cast_pos.mpr S.positive
  have wn i : 0≤w i := inv_nonneg.mpr hi.le
  have wt : ∑ i,w i=1 := by simp [w,S.positive.ne']
  have lin : mix w q=marginal P n := by
    funext x;rw [marginal,S.average]
    simp only [mix,w,q,marginal,←mul_sum,div_eq_inv_mul]
  have kt x : ∑ y,K x y=1 := Krow_total (by ring) x
  have kn x y : 0≤K x y := row_nonneg _ _ hd (sub_nonneg.mpr hd1) _ _
  have top := input_cap w (fun i => mix (q i) K) wn wt
    (fun i y => sum_nonneg (fun x _ => mul_nonneg (marginal_nonneg _ _ _) (kn _ _)))
    (fun i => by unfold mix;rw [sum_comm];simp only [←mul_sum,kt,mul_one,q,PhaseLaw.phase_total])
  have idn := mix_info w q K
  rw [lin] at idn
  simp only [K,info_row,q,←mul_assoc,←sum_mul] at idn
  have lo := Sliding.info_concave hd hd1 n w wn wt q (fun i x => marginal_nonneg _ _ _)
  change _ ≤ mutualInfoBits d (1-d) (mix w q) at lo
  rw [lin] at lo
  have meanEq : (∑ i,w i*mutualInfoBits d (1-d) (q i))=(∑ i,blockInfo d (S.phases i) n)/S.h := by
    simp only [w,q,blockInfo,←mul_sum,div_eq_inv_mul]
  rw [meanEq] at lo
  dsimp only
  refine ⟨lo,?_⟩
  apply le_of_mul_le_mul_right _ positive_log
  change mutualInfoBits d (1-d) (marginal P n)*Real.log 2 ≤ _
  rw [idn,add_mul,bits,div_mul_cancel₀ _ positive_log.ne',←meanEq]
  exact add_le_add le_rfl (by simpa only [Fintype.card_fin] using top)

/-- Comparing the two equal-length windows shifted by j raw positions in
one cyclic realization. The internal masks are independent conditional on
the full raw word; the two raw segments may have arbitrary dependence. -/
theorem shifted {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {P : Family} (S : PhaseLaw P) (i : Fin S.h) (n j : ℕ) :
    |blockInfo d (S.phases (S.advance i j)) n - blockInfo d (S.phases i) n| ≤ (j:ℝ)+bits (j+1:ℝ) := by
  let p (t : ℕ) : InputLaw t := ⟨marginal (S.phases i) t,marginal_nonneg _ _,PhaseLaw.phase_total S i t⟩
  have u := (ends hd hd1 (n:=n) (m:=j) (p (n+j))).1
  have v := (ends hd hd1 (n:=j) (m:=n) (p (j+n))).2
  simp only [p,marginal,List.ofFn_fin_append,Sliding.suffix_total _ (S.consistent i)] at u
  simp only [p,marginal,List.ofFn_fin_append,PhaseLaw.alias_prefix] at v
  change blockInfo d (S.phases i) n - _ ≤ blockInfo d (S.phases i) (n+j) ∧ blockInfo d (S.phases i) (n+j) ≤ blockInfo d (S.phases i) n+_ at u
  change blockInfo d (S.phases (S.advance i j)) n - _ ≤ blockInfo d (S.phases i) (j+n) ∧ blockInfo d (S.phases i) (j+n) ≤ blockInfo d (S.phases (S.advance i j)) n+_ at v
  rw [Nat.add_comm j n] at v
  exact abs_le.mpr ⟨by linarith [u.1,v.2],by linarith [v.1,u.2]⟩

theorem pairwise {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {P : Family} (S : PhaseLaw P) (i j : Fin S.h) (n : ℕ) :
    |blockInfo d (S.phases j) n-blockInfo d (S.phases i) n| ≤ (S.h:ℝ)-1+bits S.h := by
  let : NeZero S.h := ⟨S.positive.ne'⟩
  let k := (j-i).val
  have ae : S.advance i k = j := by
    change i+(j-i)=j
    abel
  have h := shifted hd hd1 S i n k
  rw [ae] at h
  have klt : k < S.h := (j-i).isLt
  have hk : (k:ℝ)+1≤S.h := by exact_mod_cast klt
  have lg : bits (k+1:ℝ) ≤ bits S.h := div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) hk) positive_log.le
  exact h.trans (by linarith)

/-- Uniform endpoint and hidden-phase overhead, in bits, independent of the
raw length, deletion probability, and comparison or localization constants. -/
theorem phase_information_bound {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {P : Family} (S : PhaseLaw P)
    (i : Fin S.h) (n : ℕ) :
    |blockInfo d (S.phases i) n - blockInfo d P n| ≤ (S.h:ℝ)-1+2*bits S.h := by
  let F (j : Fin S.h) := blockInfo d (S.phases j) n
  let avg := (∑ j,F j)/(S.h:ℝ)
  let C := (S.h:ℝ)-1+bits S.h
  have h : |avg-F i| ≤ C := by
    have pos : 0<(S.h:ℝ) := Nat.cast_pos.mpr S.positive
    have eq : avg-F i = (Finset.sum Finset.univ (fun j => F j-F i))/(S.h:ℝ) := by
      dsimp [avg];rw [Finset.sum_sub_distrib];simp;field_simp
    rw [eq,abs_div,abs_of_pos pos]
    apply (div_le_iff₀ pos).mpr
    apply (Finset.abs_sum_le_sum_abs (fun j => F j-F i) univ).trans
    have u := sum_le_sum (s:=univ) (fun j _ => pairwise hd hd1 S i j n)
    simpa [C,F,mul_comm,mul_add,add_mul] using u
  have b := mixture hd hd1 S n
  change avg ≤ blockInfo d P n ∧ blockInfo d P n ≤ avg+bits S.h at b
  have logpos : 0≤bits S.h := div_nonneg (Real.log_nonneg (by exact_mod_cast S.positive)) positive_log.le
  obtain ⟨h1,h2⟩ := abs_le.mp h
  change |F i - blockInfo d P n| ≤ _
  dsimp [C] at h1 h2
  exact abs_le.mpr ⟨by linarith [b.2],by linarith [b.1]⟩

/-- True block information per raw bit converges in every phase, including
for d=0,1. The cyclic identities imply stationarity of the phase average. -/
theorem phase_information_limit {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {P : Family} (S : PhaseLaw P)
    (i : Fin S.h) :
    Tendsto (fun n : ℕ => blockInfo d (S.phases i) n / n) atTop (𝓝 (rate d P)) := by
  let C := (S.h:ℝ)-1+2*bits S.h
  have t := blockInfo_tends_rate hd hd1 P S.stationary
  have e := tendsto_const_div_atTop_nhds_zero_nat C
  have l := t.sub e
  have u := t.add e
  simp only [sub_zero,add_zero] at l u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  all_goals
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    obtain ⟨lo,hi⟩ := abs_le.mp (phase_information_bound hd hd1 S i n)
    have pos : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    first
    | rw [←sub_div];exact div_le_div_of_nonneg_right (by dsimp [C];linarith) pos.le
    | rw [←add_div];exact div_le_div_of_nonneg_right (by dsimp [C];linarith) pos.le

end
end BDC.PhaseInformation
