import BDC.CyclicMean

/-! TIT VI.A. Specification on the true aligned block alphabet of one
fixed phase supplies an admissible periodic binary orbit. -/
namespace BDC.CyclicContrast
open BDC.Channel BDC.Information BDC.Source BDC.Rate BDC.Thinning BDC.PeriodicRow BDC.PeriodicScore
open BDC.Cylinders (Stationary Family mass)
open BDC.CyclicGeometry BDC.CyclicMean BDC.Contrast BDC.MeanScore
open scoped BigOperators
noncomputable section

def expand {p : ℕ} (bs : List (Raw p)) : Word := bs.flatMap List.ofFn

theorem expand_len {p : ℕ} (bs : List (Raw p)) : (expand bs).length=p*bs.length := by
  induction bs with
  | nil => simp [expand]
  | cons b bs ih =>
    change (List.ofFn b ++ expand bs).length=_
    rw [List.length_append,ih,List.length_ofFn,List.length_cons,Nat.mul_add_one,Nat.add_comm]

theorem blocks_of {p : ℕ} (k : ℕ) (u : Word) (len : u.length=p*k) :
    ∃ bs : List (Raw p), bs.length=k ∧ expand bs=u := by
  induction k generalizing u with
  | zero =>
    have h : u=[] := List.length_eq_zero_iff.mp (by simpa using len)
    exact ⟨[],rfl,h.symm⟩
  | succ k ih =>
    have hp : p≤u.length := by rw [len,Nat.mul_add_one]; omega
    let l := u.take p
    have hl : l.length=p := by simp [l,hp]
    let b : Raw p := fun i => l[↑i]'(by rw [hl]; exact i.isLt)
    have eb : List.ofFn b=l := by
      apply List.ext_getElem
      · simp [hl]
      · intros; simp [b]
    obtain ⟨rest,hr,er⟩ := ih (u.drop p) (by simp [len,Nat.mul_add_one])
    refine ⟨b::rest,by simp [hr],?_⟩
    change List.ofFn b++expand rest=u
    rw [eb,er]; exact List.take_append_drop .. 

theorem factor {P : Family} (S : System P) (i : Fin S.h) (l w r : Word)
    (div : S.h∣l.length) (h : 0 < mass (S.phases i) (l++w++r)) : 0 < mass (S.phases i) w := by
  let f := mass (S.phases i)
  have rhs := BDC.Sliding.suffix_total f (S.consistent i) r.length (l++w)
  have hfirst := Finset.single_le_sum (s:=Finset.univ) (f:=fun a : Raw r.length => f ((l++w)++List.ofFn a))
    (fun _ _ => (S.phases i _).property.1) (Finset.mem_univ r.get)
  rw [List.ofFn_get,rhs] at hfirst
  have hh := Finset.single_le_sum (s:=Finset.univ) (f:=fun a : Raw l.length => f (List.ofFn a++w))
    (fun _ _ => (S.phases i _).property.1) (Finset.mem_univ l.get)
  rw [List.ofFn_get] at hh
  exact (h.trans_le hfirst).trans_le (hh.trans_eq (aligned_prefix S i div w))

theorem supported_orbit {P : Family} (S : System P) (i : Fin S.h) :
    ∃ V : Orbit, S.h∣V.h ∧ ∀ j, 0 < mass (S.phases i) (BDC.PeriodicRow.raw V 0 (j*V.h)) := by
  classical
  let Lang (u : List (Raw S.h)) := 0 < mass (S.phases i) (expand u)
  have div (u : List (Raw S.h)) : S.h∣(expand u).length := by rw [expand_len]; exact dvd_mul_right ..
  have any : ∃ t : Raw S.h, 0 < marginal (S.phases i) S.h t := by
    obtain ⟨x,_,hx⟩ := (Finset.sum_pos_iff_of_nonneg (fun x (_ : x∈Finset.univ) =>
      marginal_nonneg (S.phases i) S.h x)).mp (by rw [phase_total S]; norm_num)
    exact ⟨x,hx⟩
  obtain ⟨x,hx⟩ := any
  obtain ⟨b,hb⟩ := S.divisible
  have havegap (u v : List (Raw S.h)) (_ : u ≠ []) (_ : v ≠ []) (hu : Lang u) (hv : Lang v) :
      ∃ c : List (Raw S.h), c.length=b ∧ Lang (u++c++v) := by
    have bound := (S.aligned i S.G le_rfl S.divisible (expand u) (expand v) (div u) (div v)).1
    have positive := (mul_pos (mul_pos S.lower_pos hu) hv).trans_le bound
    obtain ⟨z,_,hz⟩ := (Finset.sum_pos_iff_of_nonneg (fun z (_ : z∈Finset.univ) =>
      (S.phases i (expand u ++ List.ofFn z ++ expand v)).property.1)).mp positive
    obtain ⟨c,hc,ec⟩ := blocks_of (p:=S.h) b (List.ofFn z) (by rw [List.length_ofFn,hb])
    refine ⟨c,hc,?_⟩
    change 0<mass (S.phases i) (expand (u++c++v))
    change 0<mass (S.phases i) (expand u ++ List.ofFn z ++ expand v) at hz
    simpa [expand,List.flatMap_append,←ec] using hz
  obtain ⟨period,hp,pow⟩ := BDC.Periodic.periodic_of_fixed_gap Finset.univ.toList (by simp) Lang
    (fun l w r h => factor S i (expand l) (expand w) (expand r) (div l) (by simpa [Lang,expand] using h))
    ⟨[x],by simp,by simpa [Lang,expand,marginal] using hx⟩ b havegap
  let w := expand period
  have non : w≠[] := by
    intro he
    have le := congrArg List.length he
    change (expand period).length=0 at le
    rw [expand_len] at le
    exact (Nat.mul_pos S.positive (List.length_pos_iff.mpr hp)).ne' le
  refine ⟨ofPeriod w non,div period,fun j => ?_⟩
  change 0<mass (S.phases i) (BDC.PeriodicRow.raw (ofPeriod w non) 0 (j*w.length))
  rw [raw_period_word]
  have e : expand (BDC.Periodic.wordPower period j) = BDC.Periodic.wordPower w j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change expand (BDC.Periodic.wordPower period j ++ period) = BDC.Periodic.wordPower w j ++ w
      exact (List.flatMap_append ..).trans (congrArg (·++w) ih)
  exact e ▸ pow j

/-- Arbitrarily large true score contrast is obtained *in each chosen
phase*, with the common core length divisible by the phase period. -/
theorem contrast {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P)
    (hP : Stationary P) (letters : ∀ b : Bool, 0 < mass P [b]) (hQ : ∀ y,0<retained d P y)
    {D : ℝ} (hD : 0≤D) (cuts : ∀ i n m, S.h∣n → S.h∣m → seam d (S.phases i) n m ≤ D)
    (i : Fin S.h) (M : ℝ) :
    ∃ u v : Word, S.h ∣ u.length ∧ u.length=v.length ∧ 0 < mass (S.phases i) u ∧ 0 < mass (S.phases i) v ∧
      M < rowScore d (1-d) (retained d P) v - rowScore d (1-d) (retained d P) u := by
  let Q := retained d P
  let s := rowScore d (1-d) Q
  obtain ⟨V,hv,hpower⟩ := supported_orbit S i
  obtain ⟨l,U,hl,hU,pr⟩ := S.retained_product hd hd1 hP letters
  obtain ⟨a,E,_,asy⟩ := periodic_score_asymptotic V hd hd1 Q hl hU (fun _ y _ => hQ y) pr
  obtain ⟨B,_,hm⟩ := phase_mean_bounded hd hd1 S hP letters hQ hD cuts
  obtain ⟨j,hgap⟩ := not_linear (fun j => s (BDC.PeriodicRow.raw V 0 (j*V.h))) V.h V.hpos a E (rate d P) (M+B) asy
  let n := j*V.h
  let w := BDC.PeriodicRow.raw V 0 n
  let m := mean d (S.phases i) Q n
  have hn : S.h∣n := dvd_mul_of_dvd_right hv _
  have close := abs_le.mp (hm i n hn)
  change -B ≤ m-(n:ℝ)*rate d P ∧ m-(n:ℝ)*rate d P ≤ B at close
  have eq : (j:ℝ)*V.h = n := by dsimp [n]; push_cast; rfl
  rw [eq] at hgap
  change M+B < |s w-(n:ℝ)*rate d P| at hgap
  obtain ⟨⟨low,hlp,hlo⟩,⟨high,hhp,hhi⟩⟩ := support_range
      (marginal (S.phases i) n) (fun x => s (List.ofFn x)) (marginal_nonneg _ n) (phase_total S i n)
  change s (List.ofFn low) ≤ m at hlo
  change m ≤ s (List.ofFn high) at hhi
  rcases lt_abs.mp hgap with ht|ht
  · exact ⟨List.ofFn low,w,by simpa using hn,by simp [w,raw_len],hlp,hpower j,by change M < s w - s _; linarith⟩
  · exact ⟨w,List.ofFn high,by simpa [w,raw_len] using hn,by simp [w,raw_len],hpower j,hhp,by change M < s _ - s w; linarith⟩

end
end BDC.CyclicContrast
