import BDC.PeriodicScore
import BDC.MeanScore

/-! TIT VI.A. A supported periodic word, a bounded-error mean score slope and
the negative half-log term imply arbitrary same-length score contrast. -/
namespace BDC.Contrast
open BDC.Channel BDC.PeriodicRow BDC.PeriodicScore BDC.Information BDC.Source BDC.Rate
open BDC.Cylinders (Stationary Family mass)
open BDC.Thinning (retained retained_product)
open scoped BigOperators
noncomputable section

def ofPeriod (w : Word) (hw : w ≠ []) : Orbit where
  h := w.length
  hpos := List.length_pos_iff.mpr hw
  bit s := w[s % w.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hw))
  periodic s := by simp

private theorem raw_at (V : Orbit) (s n i : ℕ) (hi : i < n) :
    (raw V s n)[i]'(by rw [raw_len]; exact hi) = V.bit (s+i) := by
  induction n generalizing s i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [raw]
    | succ i =>
      simp only [raw, List.getElem_cons_succ]
      rw [ih (s+1) i (by omega), show s+1+i = s+(i+1) by omega]

theorem raw_period_word (w : Word) (hw : w ≠ []) (j : ℕ) :
    raw (ofPeriod w hw) 0 (j*w.length) = BDC.Periodic.wordPower w j := by
  let V := ofPeriod w hw
  have one : raw V 0 w.length = w := by
    apply List.ext_getElem (raw_len ..)
    intro i hi _
    rw [raw_at V 0 w.length i (by simpa only [raw_len] using hi)]
    simp only [V,ofPeriod,Nat.zero_add,Nat.mod_eq_of_lt (by simpa only [raw_len] using hi)]
  induction j with
  | zero => simp [BDC.Periodic.wordPower,raw]
  | succ j ih =>
    rw [Nat.succ_mul,PeriodicScore.raw_append, Nat.zero_add,
      show raw (ofPeriod w hw) (j*w.length) w.length = raw V 0 w.length by
        simpa only [Nat.zero_add,V,ofPeriod] using PeriodicScore.raw_phase V 0 j w.length, ih, one]
    rfl

/-- Subtracting twice the estimate at n from the estimate at 2n eliminates
both linear slopes; the half-log term that remains is unbounded. -/
theorem not_linear (F : ℕ → ℝ) (h : ℕ) (hh : 0 < h) (a K β D : ℝ)
    (asymptotic : ∀ j : ℕ, |F j - ((j*h:ℝ)*a - bits ((j*h:ℝ)+1)/2)| ≤ K) :
    ∃ j : ℕ, D < |F j - (j*h:ℝ)*β| := by
  by_contra! bounded
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c := K+D
  have hb (j : ℕ) : |((j*h:ℝ)*(a-β) - bits ((j*h:ℝ)+1)/2)| ≤ c := by
    have hu := abs_le.mp (asymptotic j)
    have hv := abs_le.mp (bounded j)
    unfold c
    apply abs_le.mpr
    constructor <;> nlinarith
  obtain ⟨j,hj⟩ := exists_nat_gt (Real.exp ((6*c+1)*Real.log 2))
  let m := (j:ℝ)*(h:ℝ)
  have ht : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hbig : 6*c+1 < bits (m+1) := by
    unfold bits
    rw [lt_div_iff₀ l2, ← Real.exp_lt_exp, Real.exp_log (by linarith)]
    dsimp [m]
    nlinarith [mul_nonneg (show 0 ≤ (j:ℝ) by positivity) (show 0 ≤ (h:ℝ)-1 by linarith)]
  have scale : bits (2*m+1) ≤ 1 + bits (m+1) := by
    unfold bits
    have ht := Real.log_le_log (show 0 < 2*m+1 by linarith) (show 2*m+1 ≤ 2*(m+1) by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at ht
    apply (div_le_iff₀ l2).mpr
    rw [add_mul,div_mul_cancel₀ _ l2.ne',one_mul]
    exact ht
  have h1 := (abs_le.mp (hb j)).1
  have h2 := (abs_le.mp (hb (2*j))).2
  change _ ≤ m*(a-β)-bits (m+1)/2 at h1
  push_cast at h2
  rw [mul_assoc (2:ℝ) (j:ℝ) (h:ℝ)] at h2
  change 2*m*(a-β)-bits (2*m+1)/2 ≤ c at h2
  nlinarith

theorem support_range {ι : Type*} [Fintype ι] (p s : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i,p i=1) :
    (∃ i, 0 < p i ∧ s i ≤ ∑ t,p t * s t) ∧ (∃ i, 0 < p i ∧ ∑ t,p t*s t ≤ s i) := by
  have he : ∃ t ∈ Finset.univ, 0 < p t :=
    (Finset.sum_pos_iff_of_nonneg (fun i _ => hp i)).mp (by rw [h1]; norm_num)
  obtain ⟨t,ht,htp⟩ := he
  let M := ∑ t,p t*s t
  have low (s' : ι → ℝ) : ∃ i, 0 < p i ∧ s' i ≤ ∑ t,p t*s' t := by
    let A := ∑ t,p t*s' t
    by_contra! h
    have weak (i : ι) : p i*A ≤ p i*s' i := by
      by_cases hz : p i = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (h i (lt_of_le_of_ne (hp i) (Ne.symm hz))).le (hp i)
    have hs := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => weak i)
      ⟨t,ht,mul_lt_mul_of_pos_left (h t htp) htp⟩
    rw [← Finset.sum_mul,h1,one_mul] at hs
    exact (lt_irrefl A) hs
  refine ⟨low s, ?_⟩
  obtain ⟨i,hi,hs⟩ := low (fun i => -s i)
  exact ⟨i,hi, by simpa only [mul_neg,Finset.sum_neg_distrib,neg_le_neg_iff] using hs⟩

/-- Fixed-gap source support supplies a concrete periodic raw orbit. -/
theorem supported_orbit (P : Family) (hP : Stationary P) (g : ℕ) {c C : ℝ} (hc : 0 < c)
    (bounds : ProductBounds P g c C) (letter : 0 < mass P [false]) :
    ∃ V : Orbit, ∀ j, 0 < mass P (raw V 0 (j*V.h)) := by
  have hlang := BDC.Periodic.periodic_of_fixed_gap [false,true] (fun b => by cases b <;> simp)
    (fun w => 0 < mass P w) (fun l w r h =>
      (h.trans_le (BDC.Cylinders.prefix_mass_le P hP (l++w) r)).trans_le
        (BDC.Cylinders.suffix_mass_le P hP l w))
    ⟨[false],by simp,letter⟩ g (fun u v _ _ hu hv => by
      have h := (mul_pos (mul_pos hc hu) hv).trans_le (bounds g le_rfl u v).1
      obtain ⟨z,_,hz⟩ := (Finset.sum_pos_iff_of_nonneg (s := Finset.univ)
        (fun z _ => (P (u ++ List.ofFn z ++ v)).property.1)).mp h
      exact ⟨List.ofFn z,List.length_ofFn,hz⟩)
  obtain ⟨w,hw,hpow⟩ := hlang
  refine ⟨ofPeriod w hw,fun j => ?_⟩
  change 0 < mass P (raw (ofPeriod w hw) 0 (j*w.length))
  rw [raw_period_word]
  exact hpow j

/-- The actual, unphased same-length row-score contrast in TIT VI.A. The
uniform expected old seam cost is the localization input supplied upstream. -/
theorem unbounded_supported_contrast {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (P : Family) (hP : Stationary P) (g : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (bounds : ProductBounds P g c C) (letters : ∀ b : Bool, 0 < mass P [b])
    {D : ℝ} (hD : 0 ≤ D) (hseam : ∀ n m, BDC.MeanScore.seam d P n m ≤ D) (M : ℝ) :
    ∃ u v : Word, u.length = v.length ∧ 0 < mass P u ∧ 0 < mass P v ∧
      M < rowScore d (1-d) (retained d P) v - rowScore d (1-d) (retained d P) u := by
  let Q := retained d P
  let score := rowScore d (1-d) Q
  obtain ⟨V,hV⟩ := supported_orbit P hP g hc bounds (letters false)
  obtain ⟨l,u,hl,hu,prod⟩ := retained_product hd hd1 P hP g hc hC bounds letters
  have qpos := BDC.ScoreGain.retained_positive hd hd1 P hP g hc hC bounds letters
  obtain ⟨a,K,_,asy⟩ := periodic_score_asymptotic V hd hd1 Q hl hu (fun _ y _ => qpos y) prod
  obtain ⟨B,_,hm⟩ := BDC.MeanScore.mean_within_constant hd hd1 P hP g hc hC bounds letters hD hseam
  obtain ⟨j,hgap⟩ := not_linear (fun j => score (raw V 0 (j*V.h))) V.h V.hpos a K
    (rate d P) (M+B) asy
  let n := j*V.h
  let w := raw V 0 n
  let m := BDC.MeanScore.mean d P Q n
  have hmass := hV j
  have close := abs_le.mp (hm n)
  change -B ≤ m-(n:ℝ)*rate d P ∧ m-(n:ℝ)*rate d P ≤ B at close
  have hn : (j:ℝ)*V.h = n := by dsimp [n]; push_cast; rfl
  rw [hn] at hgap
  change M+B < |score w-(n:ℝ)*rate d P| at hgap
  obtain ⟨⟨low,hlp,hlo⟩,⟨high,hhp,hhi⟩⟩ := support_range
    (marginal P n) (fun x => score (List.ofFn x))
    (marginal_nonneg P n) (marginal_total P hP n)
  change score (List.ofFn low) ≤ m at hlo
  change m ≤ score (List.ofFn high) at hhi
  rcases lt_abs.mp hgap with ht|ht
  · exact ⟨List.ofFn low,w,by simp [w,raw_len],hlp,hmass,by change M < score w-score _; linarith⟩
  · exact ⟨w,List.ofFn high,by simp [w,raw_len],hmass,hhp,by change M < score _-score w; linarith⟩

end
end BDC.Contrast
