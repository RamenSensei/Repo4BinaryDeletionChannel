import BDC.PatchScore
import BDC.CyclicTrace
import BDC.Sliding

/-! TIT VI.A. Finite shifts across cyclic phases change every n-symbol
row-score mean by a bounded amount. The compared rows have the same raw
length and use the stationary retained law as their common reference. -/
namespace BDC.CyclicMean
open BDC.Channel BDC.Information BDC.RowSplit BDC.RawGrid BDC.IntervalEntropy BDC.Source BDC.Thinning
open BDC.Cylinders (Stationary Family mass)
open BDC.Rate BDC.CyclicGeometry BDC.MeanScore BDC.ShiftAverage
open scoped BigOperators Topology
open Filter
noncomputable section

theorem alias_prefix {P : Family} (S : System P) (i : Fin S.h) (n : ℕ) (u : Word) :
    ∑ x : Raw n, mass (S.phases i) (List.ofFn x++u) = mass (S.phases (S.advance i n)) u := by
  rw [BDC.Sliding.shift_prefix]
  have sh (i : Fin S.h) (k : ℕ) : shiftBy k (mass (S.phases i))=mass (S.phases (S.advance i k)) := by
    induction k with
    | zero => have ei : S.advance i 0=i := Fin.ext (by simp [System.advance,Nat.mod_eq_of_lt i.isLt])
              rw [ei]; rfl
    | succ k ih =>
      change shiftOp (shiftBy k (mass (S.phases i)))=_
      rw [ih]
      funext w
      rw [S.move]
      congr 2
      apply Fin.ext
      simp only [System.advance,Nat.mod_add_mod,Nat.add_assoc]
  rw [sh]

theorem aligned_prefix {P : Family} (S : System P) (i : Fin S.h) {n : ℕ} (hn : S.h ∣ n) (u : Word) :
    ∑ x : Raw n, mass (S.phases i) (List.ofFn x++u) = mass (S.phases i) u := by
  rw [alias_prefix]
  have ei : S.advance i n=i := by
    obtain ⟨k,rfl⟩ := hn
    apply Fin.ext
    simp [System.advance,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]
  rw [ei]

theorem phase_total {P : Family} (S : System P) (i : Fin S.h) (n : ℕ) :
    ∑ x, marginal (S.phases i) n x=1 := by
  simpa only [marginal,List.nil_append,(S.consistent i).1] using BDC.Sliding.suffix_total _ (S.consistent i) n []

theorem product_constant {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P)
    (hP : Stationary P) (letters : ∀ b : Bool, 0 < mass P [b]) :
    ∃ k : ℝ, 1 ≤ k ∧ ∀ u v, let Q := retained d P
      Q u*Q v/k ≤ Q (u++v) ∧ Q (u++v) ≤ k*Q u*Q v := by
  obtain ⟨l,U,hl,hU,hprod⟩ := S.retained_product hd hd1 hP letters
  let k := max 1 (max U l⁻¹)
  have hk : 0 < k := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨k,le_max_left ..,fun u v => ?_⟩
  let Q := retained d P
  have pr := hprod u v
  have un : 0 ≤ Q u := ENNReal.toReal_nonneg
  have vn : 0 ≤ Q v := ENNReal.toReal_nonneg
  have lk : l⁻¹ ≤ k := (le_max_right ..).trans (le_max_right ..)
  have uk : U ≤ k := (le_max_left ..).trans (le_max_right ..)
  have lK : 1 ≤ l*k := by simpa [hl.ne'] using mul_le_mul_of_nonneg_left lk hl.le
  constructor
  · apply (div_le_iff₀ hk).mpr
    have hh := mul_le_mul_of_nonneg_right pr.1 hk.le
    change l * Q u * Q v*k ≤ Q (u++v)*k at hh
    change Q u*Q v ≤ Q (u++v)*k
    nlinarith [mul_le_mul_of_nonneg_right lK (mul_nonneg un vn)]
  · exact pr.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right uk un) vn)

theorem one_end {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (Q : Word → ℝ) (hQ : ∀ w,0<Q w)
    (K : ℝ) (hk : 0<K) (prod : ∀ u v, Q u*Q v/K ≤ Q (u++v) ∧ Q (u++v) ≤ K*Q u*Q v) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (b : Bool) (x : Word),
      let s := rowScore d (1-d) Q
      |s ([b]++x)-s x| ≤ E ∧ |s (x++[b])-s x| ≤ E := by
  let s := rowScore d (1-d) Q
  let t := crossEntropy d (1-d) Q
  let m := ∑ b : Bool, (|s [b]|+|t [b]|)
  refine ⟨|bits K|+m,add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)),?_⟩
  intro b x
  have tm : |s [b]|+|t [b]| ≤ m := Finset.single_le_sum (fun j (_ : j∈Finset.univ) =>
    add_nonneg (abs_nonneg (s [j])) (abs_nonneg (t [j]))) (Finset.mem_univ b)
  have l1 := (BDC.PatchScore.split hd hd1 Q hQ K hk prod [b] x).1
  have l2 := (BDC.PatchScore.split hd hd1 Q hQ K hk prod x [b]).1
  have h1 := (abs_le.mp (abs_cross_append hd (sub_nonneg.mpr hd1) (by ring) Q hQ K hk prod [b] x)).2
  have h2 := (abs_le.mp (abs_cross_append hd (sub_nonneg.mpr hd1) (by ring) Q hQ K hk prod x [b])).2
  have e1 := (row_growth hd (sub_nonneg.mpr hd1) (by ring) [b] x).2.1
  have e2 := (row_growth hd (sub_nonneg.mpr hd1) (by ring) x [b]).1
  have sl : -m ≤ s [b] := by linarith [neg_abs_le (s [b]),abs_nonneg (t [b])]
  have su : t [b] ≤ m := by linarith [le_abs_self (t [b]),abs_nonneg (s [b])]
  have bi := le_abs_self (bits K)
  dsimp only [s,t] at sl su
  dsimp only
  constructor <;> apply abs_le.mpr <;> constructor
  · linarith
  · rw [BDC.PatchScore.score_H,BDC.PatchScore.score_H]; linarith
  · linarith
  · rw [BDC.PatchScore.score_H,BDC.PatchScore.score_H]; linarith

private theorem mean_split (d : ℝ) (P : Family) (Q : Word → ℝ) (a b : ℕ) :
    mean d P Q (a+b) = ∑ x : Raw a, ∑ y : Raw b, mass P (List.ofFn x ++ List.ofFn y) *
      rowScore d (1-d) Q (List.ofFn x ++ List.ofFn y) := by
  rw [mean,←(Fin.appendEquiv a b).sum_comp (fun x => marginal P (a+b) x * rowScore d (1-d) Q (List.ofFn x)),Fintype.sum_prod_type]
  simp [Fin.appendEquiv,marginal,List.ofFn_fin_append]

private theorem weighted {X Y : Type*} [Fintype X] [Fintype Y] (w : X → Y → ℝ) (s t : X → Y → ℝ)
    (nn : ∀ x y,0 ≤ w x y) (total : ∑ x,∑ y,w x y = 1) (E : ℝ) (bound : ∀ x y,|s x y-t x y| ≤ E) :
    |(∑ x, ∑ y, w x y*s x y) - ∑ x, ∑ y, w x y*t x y| ≤ E := by
  simp only [←Finset.sum_sub_distrib,←mul_sub]
  calc
    _ ≤ ∑ x, |∑ y,w x y*(s x y-t x y)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ x, ∑ y, |w x y*(s x y-t x y)| := Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs ..)
    _ ≤ ∑ x, ∑ y, w x y*E := Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => by
      rw [abs_mul,abs_of_nonneg (nn ..)]; exact mul_le_mul_of_nonneg_left (bound ..) (nn ..)))
    _ = _ := by simp only [←Finset.sum_mul,total,one_mul]

private theorem mean_adj {d : ℝ} {P : Family} (S : System P) (Q : Word → ℝ) {E : ℝ}
    (ends : ∀ (b : Bool) (x : Word), let s:=rowScore d (1-d) Q
      |s ([b]++x)-s x| ≤ E ∧ |s (x++[b])-s x| ≤ E) (i : Fin S.h) (n : ℕ) :
    |mean d (S.phases (S.advance i 1)) Q n - mean d (S.phases i) Q n| ≤ 2*E := by
  let f := S.phases i
  let s := rowScore d (1-d) Q
  let w {a b : Nat} (x : Raw a) (y : Raw b) := mass f (List.ofFn x++List.ofFn y)
  have nn {a b : Nat} (x : Raw a) (y : Raw b) : 0≤w x y := (f _).property.1
  have total (a b : Nat) : ∑ x : Raw a,∑ y : Raw b,w x y=1 := by
    simp only [w,f,BDC.Sliding.suffix_total _ (S.consistent i)]; exact phase_total S i a
  have f1 (x : Raw 1) : List.ofFn x=[x 0] := by simp [List.ofFn_succ]
  have left := weighted (w (a:=1) (b:=n)) (fun x y => s (List.ofFn x++List.ofFn y)) (fun _ y => s (List.ofFn y))
    nn (total 1 n) E (fun x y => by rw [f1]; exact (ends _ _).1)
  have right := weighted (w (a:=n) (b:=1)) (fun x y => s (List.ofFn x++List.ofFn y)) (fun x _ => s (List.ofFn x))
    nn (total n 1) E (fun x y => by rw [f1]; exact (ends _ _).2)
  have lm : (∑ x : Raw 1, ∑ y : Raw n,w x y*s (List.ofFn y))=mean d (S.phases (S.advance i 1)) Q n := by
    rw [Finset.sum_comm]; simp only [w,f,←Finset.sum_mul,alias_prefix]; rfl
  have rm : (∑ x : Raw n, ∑ y : Raw 1,w x y*s (List.ofFn x))=mean d f Q n := by
    simp only [w,f,←Finset.sum_mul,BDC.Sliding.suffix_total _ (S.consistent i)]; rfl
  rw [←mean_split d f Q 1 n,lm] at left
  rw [←mean_split d f Q n 1,rm] at right
  rw [Nat.add_comm 1 n] at left
  exact (abs_sub_le _ (mean d f Q (n+1)) _).trans (by rw [abs_sub_comm]; linarith)

theorem mean_mixture {P : Family} (S : System P) (d : ℝ) (Q : Word → ℝ) (n : ℕ) :
    mean d P Q n = (∑ i, mean d (S.phases i) Q n)/S.h := by
  simp only [mean,marginal,S.average,div_eq_mul_inv,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro x _; ring

/-- Every phase has the same asymptotic mean slope, before any localization
estimate is invoked. -/
theorem phase_mean_comparison {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P)
    (hP : Stationary P) (letters : ∀ b : Bool, 0 < mass P [b]) (hQ : ∀ y,0<retained d P y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i n, |mean d (S.phases i) (retained d P) n - mean d P (retained d P) n| ≤ C := by
  let Q := retained d P
  obtain ⟨K,hK,prod⟩ := product_constant hd hd1 S hP letters
  obtain ⟨E,hE,ends⟩ := one_end hd.le hd1.le Q hQ K (zero_lt_one.trans_le hK) prod
  let i0 : Fin S.h := ⟨0,S.positive⟩
  let m (i : Fin S.h) (n : ℕ) := mean d (S.phases i) Q n
  have around (t n : ℕ) : |m (S.advance i0 t) n - m i0 n| ≤ t*(2*E) := by
    induction t with
    | zero => simp [m,i0,System.advance]
    | succ t ih =>
      have ar : S.advance (S.advance i0 t) 1 = S.advance i0 (t+1) :=
        Fin.ext (by simp [System.advance,Nat.mod_add_mod,Nat.add_assoc])
      have st := mean_adj S Q ends (S.advance i0 t) n
      rw [ar] at st
      exact (abs_sub_le _ (m (S.advance i0 t) n) _).trans (by
        change _ ≤ (↑(t+1):ℝ)*(2*E)
        push_cast
        change |m _ n - m _ n| ≤ 2*E at st
        linarith)
  let C := (S.h:ℝ)*(2*E)
  have per (i : Fin S.h) (n : ℕ) : |m i n-m i0 n| ≤ C := by
    have av : S.advance i0 i.val=i := Fin.ext (by simp [i0,System.advance,Nat.mod_eq_of_lt i.isLt])
    rw [←av]
    exact (around i.val n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) (by positivity))
  have avg (n : ℕ) : |mean d P Q n-m i0 n| ≤ C := by
    rw [mean_mixture S]
    have pos : 0 < (S.h : ℝ) := Nat.cast_pos.mpr S.positive
    have eq : (∑ i : Fin S.h,m i n)/(S.h:ℝ)-m i0 n = (∑ i : Fin S.h,(m i n-m i0 n))/(S.h:ℝ) := by
      simp [Finset.sum_sub_distrib]; field_simp
    rw [eq,abs_div,abs_of_pos pos]
    apply (div_le_iff₀ pos).mpr
    exact (Finset.abs_sum_le_sum_abs ..).trans (by
      have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => per i n)
      simpa [mul_comm] using hh)
  refine ⟨2*C,by dsimp [C]; positivity,?_⟩
  intro i n
  exact (abs_sub_le _ (m i0 n) _).trans (by rw [abs_sub_comm (m i0 n)]; linarith [per i n,avg n])

theorem phase_mean_limit {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P)
    (hP : Stationary P) (letters : ∀ b : Bool, 0 < mass P [b]) (hQ : ∀ y,0<retained d P y) (i : Fin S.h) :
    Tendsto (fun n : ℕ => mean d (S.phases i) (retained d P) n / n) atTop (𝓝 (rate d P)) := by
  obtain ⟨C,_,bound⟩ := phase_mean_comparison hd hd1 S hP letters hQ
  have t := mean_tends_rate_positive hd hd1 P hP hQ
  have e := tendsto_const_div_atTop_nhds_zero_nat C
  have lo := t.sub e
  have hi := t.add e
  simp only [sub_zero,add_zero] at lo hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  all_goals
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    obtain ⟨l,u⟩ := abs_le.mp (bound i n)
    have pos : (0:ℝ)<n := Nat.cast_pos.mpr hn
    first
    | rw [←sub_div]; exact div_le_div_of_nonneg_right (by linarith) pos.le
    | rw [←add_div]; exact div_le_div_of_nonneg_right (by linarith) pos.le

theorem seam_mixture {P : Family} (S : System P) (d : ℝ) (n m : ℕ) :
    seam d P n m = (∑ i,seam d (S.phases i) n m)/S.h := by
  unfold seam
  rw [div_eq_mul_inv]
  simp only [S.average,div_eq_mul_inv,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]; arg 2; intro x; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- TIT (8) in every phase on the original raw block grid. Input stationarity
is required only for the phase mixture. -/
theorem phase_mean_bounded {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P)
    (hP : Stationary P) (letters : ∀ b : Bool, 0 < mass P [b]) (hQ : ∀ y,0<retained d P y)
    {D : ℝ} (hD : 0≤D) (cuts : ∀ i n m, S.h∣n → S.h∣m → seam d (S.phases i) n m ≤ D) :
    ∃ B : ℝ, 0≤B ∧ ∀ i n, S.h ∣ n →
      |mean d (S.phases i) (retained d P) n - n*rate d P| ≤ B := by
  let Q := retained d P
  let F (k : ℕ) := mean d P Q (S.h*k)
  have hpos : (0:ℝ) < S.h := Nat.cast_pos.mpr S.positive
  obtain ⟨K,hK,prod⟩ := product_constant hd hd1 S hP letters
  have b0 : 0 ≤ bits K := div_nonneg (Real.log_nonneg hK) (Real.log_nonneg (by norm_num))
  have hh (n m : ℕ) (hn : S.h∣n) (hm : S.h∣m) : seam d P n m ≤ D := by
    rw [seam_mixture S]
    apply (div_le_iff₀ hpos).mpr
    have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cuts i n m hn hm)
    simpa [mul_comm] using hu
  have defec (k j : ℕ) : |F (k+j)-F k-F j| ≤ bits K+D := by
    have drift := abs_le.mp (mean_defect hd.le hd1.le P hP Q hQ K (zero_lt_one.trans_le hK) prod (S.h*k) (S.h*j))
    have cb := hh (S.h*k) (S.h*j) (dvd_mul_right ..) (dvd_mul_right ..)
    have cc := seam_nonneg hd.le hd1.le P (S.h*k) (S.h*j)
    dsimp [F]; rw [Nat.mul_add]
    exact abs_le.mpr ⟨by linarith [drift.1],by linarith [drift.2]⟩
  let K' := bits K+D
  have hkp : 0 ≤ K' := add_nonneg b0 hD
  obtain ⟨a,close⟩ := BDC.PeriodicScore.slope_of_defect F hkp defec
  have st : Tendsto (fun k : ℕ => F k/k) atTop (𝓝 a) := by
    have e := tendsto_const_div_atTop_nhds_zero_nat K'
    have low := (tendsto_const_nhds (x:=a)).sub e
    have high := (tendsto_const_nhds (x:=a)).add e
    simp only [sub_zero,add_zero] at low high
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    all_goals
      filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
      obtain ⟨l,u⟩ := abs_le.mp (close k)
      have pos : (0:ℝ)<k := Nat.cast_pos.mpr hk
      first
      | apply (le_div_iff₀ pos).mpr; rw [sub_mul,div_mul_cancel₀ _ pos.ne']; linarith
      | apply (div_le_iff₀ pos).mpr; rw [add_mul,div_mul_cancel₀ _ pos.ne']; linarith
  have tk : Tendsto (fun k : ℕ => S.h*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k S.positive) tendsto_id
  have actual := (tendsto_const_nhds (x := (S.h:ℝ))).mul ((mean_tends_rate_positive hd hd1 P hP hQ).comp tk)
  have st' : Tendsto (fun k : ℕ => F k/k) atTop (𝓝 ((S.h:ℝ)*rate d P)) := by
    apply actual.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    have kp : (0:ℝ)<k := Nat.cast_pos.mpr hk
    change (S.h:ℝ)*(_/((S.h*k:ℕ):ℝ))=F k/k
    dsimp [F,Q]; push_cast; field_simp
  have ident := tendsto_nhds_unique st st'
  obtain ⟨E,hE,ab⟩ := phase_mean_comparison hd hd1 S hP letters hQ
  refine ⟨K'+E,add_nonneg hkp hE,?_⟩
  intro i n hn
  obtain ⟨k,rfl⟩ := hn
  have hk := close k
  rw [ident] at hk
  have e : (k:ℝ)*((S.h:ℝ)*rate d P) = (S.h*k:ℕ)*rate d P := by push_cast; ring
  rw [e] at hk
  exact (abs_sub_le _ (F k) _).trans (by linarith [ab i (S.h*k)])

end
end BDC.CyclicMean
