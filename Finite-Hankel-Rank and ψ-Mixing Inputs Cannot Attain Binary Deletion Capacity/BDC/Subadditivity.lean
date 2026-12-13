import BDC.Rate
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-! Data processing under a deterministic output map, applied to the map that
forgets the cut between two independent deletion experiments. All intermediate
relative entropies in this file use natural logarithms. -/
namespace BDC.Subadditivity

open BDC.Channel BDC.Information
open scoped BigOperators
noncomputable section

def term (a b : ℝ) := a * (Real.log a - Real.log b)

private theorem tangent {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (habs : 0 < a → 0 < b) (hA : 0 < A) (hB : 0 < B) :
    a * (Real.log A - Real.log B) + a - b*A/B ≤ term a b := by
  by_cases haz : a = 0
  · subst a
    simp [term, div_nonneg (mul_nonneg hb hA.le) hB.le]
  have hap := lt_of_le_of_ne ha (Ne.symm haz)
  have hbp := habs hap
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hbp hA) (mul_pos hB hap))
  rw [Real.log_div (mul_pos hbp hA).ne' (mul_pos hB hap).ne',
    Real.log_mul hbp.ne' hA.ne', Real.log_mul hB.ne' hap.ne'] at h
  have hz := mul_le_mul_of_nonneg_left h ha
  have reduce : a * (b*A/(B*a) - 1) = b*A/B - a := by
    field_simp
  rw [reduce] at hz
  unfold term
  linarith

variable {ι κ υ : Type*} [Fintype ι] [Fintype κ] [Fintype υ]

def divNat (u v : ι → ℝ) : ℝ := ∑ i, term (u i) (v i)

theorem log_sum (u v : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hab : ∀ i, 0 < u i → 0 < v i) :
    term (∑ i, u i) (∑ i, v i) ≤ divNat u v := by
  let A := ∑ i, u i
  let B := ∑ i, v i
  have ha : 0 ≤ A := Finset.sum_nonneg fun i _ => hu i
  by_cases hA : 0 < A
  · obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hu i)).mp hA
    have hB : 0 < B := (hab i hi).trans_le (Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i))
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => tangent (hu i) (hv i) (hab i) hA hB)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul] at h
    change A * (Real.log A - Real.log B) + A - B * A / B ≤ _ at h
    have hcancel : B*A/B = A := by field_simp
    change A * (Real.log A - Real.log B) ≤ ∑ i, term (u i) (v i)
    simpa only [hcancel, add_sub_cancel_right] using h
  · have hzero : ∀ i, u i = 0 := by
      intro i
      have h := Finset.single_le_sum (s := Finset.univ) (fun j _ => hu j) (Finset.mem_univ i)
      change u i ≤ A at h
      linarith [hu i]
    simp [term, divNat, hzero]

def push [DecidableEq κ] (f : ι → κ) (u : ι → ℝ) (j : κ) :=
  ∑ i, if f i = j then u i else 0

theorem sum_push [DecidableEq κ] (f : ι → κ) (u : ι → ℝ) :
    ∑ j, push f u j = ∑ i, u i := by
  unfold push
  rw [Finset.sum_comm]
  simp

omit [Fintype κ] in
private theorem push_nonneg [DecidableEq κ] (f : ι → κ) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (j : κ) : 0 ≤ push f u j := Finset.sum_nonneg fun i _ => by split <;> simp [hu]

/-- Finitely supported data processing (allowing zero probabilities). -/
theorem data_processing [DecidableEq κ] (f : ι → κ) (u v : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hab : ∀ i, 0 < u i → 0 < v i) :
    divNat (push f u) (push f v) ≤ divNat u v := by
  calc
    _ ≤ ∑ y, push f (fun i => term (u i) (v i)) y := by
      apply Finset.sum_le_sum
      intro j _
      have h := log_sum (fun i => if f i = j then u i else 0)
        (fun i => if f i = j then v i else 0)
        (fun i => by split <;> simp [hu]) (fun i => by split <;> simp [hv])
        (fun i => by by_cases he : f i = j <;> simp only [he, ↓reduceIte]; exact hab i; exact id)
      apply le_trans h
      apply le_of_eq
      unfold push divNat
      apply Finset.sum_congr rfl
      intro i _
      by_cases he : f i = j <;> simp [he, term]
    _ = _ := sum_push f _

def mix (p : ι → ℝ) (K : ι → κ → ℝ) (y : κ) := ∑ x, p x * K x y
def info (p : ι → ℝ) (K : ι → κ → ℝ) := ∑ x, p x * divNat (K x) (mix p K)

omit [Fintype κ] in
private theorem pos_mix {p : ι → ℝ} {K : ι → κ → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hK : ∀ x y, 0 ≤ K x y) {x : ι} {y : κ}
    (h : 0 < p x) (w : 0 < K x y) : 0 < mix p K y :=
  (mul_pos h w).trans_le (Finset.single_le_sum (f := fun z => p z * K z y)
    (fun z _ => mul_nonneg (hp z) (hK z y)) (Finset.mem_univ x))

omit [Fintype υ] in
theorem push_mix [DecidableEq υ] (p : ι → ℝ) (K : ι → κ → ℝ) (f : κ → υ) :
    mix p (fun x => push f (K x)) = push f (mix p K) := by
  funext y
  unfold mix push
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  split <;> simp [*]

theorem info_push [DecidableEq υ] (p : ι → ℝ) (K : ι → κ → ℝ) (f : κ → υ)
    (hp : ∀ x, 0 ≤ p x) (hK : ∀ x y, 0 ≤ K x y) :
    info p (fun x => push f (K x)) ≤ info p K := by
  simp only [info, push_mix]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : p x = 0
  · simp [hx]
  apply mul_le_mul_of_nonneg_left _ (hp x)
  exact data_processing f _ _ (hK x) (fun y => Finset.sum_nonneg
    (fun t _ => mul_nonneg (hp t) (hK t y))) (fun _ hw => pos_mix hp hK
      (lt_of_le_of_ne (hp x) (Ne.symm hx)) hw)

private theorem mix_total {p : ι → ℝ} {K : ι → κ → ℝ}
    (h1 : ∑ x, p x = 1) (hK : ∀ x, ∑ y, K x y = 1) :
    ∑ y, mix p K y = 1 := by
  unfold mix
  rw [Finset.sum_comm]
  simpa only [← Finset.mul_sum, hK, mul_one] using h1

theorem to_reference (p : ι → ℝ) (K : ι → κ → ℝ) (q : κ → ℝ) :
    info p K + divNat (mix p K) q = ∑ x, p x * divNat (K x) q := by
  unfold info divNat
  have regroup : ∑ y, term (mix p K y) (q y) =
      ∑ x, p x * ∑ y, K x y * (Real.log (mix p K y) - Real.log (q y)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp only [term, ← mul_assoc, ← Finset.sum_mul, mix]
  rw [regroup, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  unfold term
  ring

private theorem term_prod {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : 0 < a → 0 < b) (hd : 0 < c → 0 < d) :
    term (a*c) (b*d) = c * term a b + a * term c d := by
  by_cases haz : a = 0
  · simp [haz, term]
  by_cases hcz : c = 0
  · simp [hcz, term]
  simp only [term, Real.log_mul haz hcz,
    Real.log_mul (hb (lt_of_le_of_ne ha (Ne.symm haz))).ne'
      (hd (lt_of_le_of_ne hc (Ne.symm hcz))).ne']
  ring

private theorem info_pair (p : ι → ℝ) (K : ι → κ → ℝ) (L : ι → υ → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) (hK : ∀ x y, 0 ≤ K x y)
    (hL : ∀ x z, 0 ≤ L x z) (k1 : ∀ x, ∑ y, K x y = 1) (l1 : ∀ x, ∑ z, L x z = 1) :
    info p (fun x (yz : κ × υ) => K x yz.1 * L x yz.2) ≤ info p K + info p L := by
  let J (x : ι) (yz : κ × υ) := K x yz.1 * L x yz.2
  let q (yz : κ × υ) := mix p K yz.1 * mix p L yz.2
  have hJ (x : ι) (yz : κ × υ) : 0 ≤ J x yz := mul_nonneg (hK ..) (hL ..)
  have j1 (x : ι) : ∑ yz, J x yz = 1 := by
    simp only [J,Fintype.sum_prod_type, ← Finset.mul_sum,l1,mul_one,k1]
  have kn : ∀ y, 0 ≤ mix p K y := fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hK x y)
  have ln : ∀ z, 0 ≤ mix p L z := fun z => Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hL x z)
  have hn : ∀ yz, 0 ≤ mix p J yz := fun yz => Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hJ x yz)
  have hab (yz : κ × υ) (hyz : 0 < mix p J yz) : 0 < q yz := by
    obtain ⟨x, _, hx⟩ := (Finset.sum_pos_iff_of_nonneg (s := Finset.univ)
      (fun x _ => mul_nonneg (hp x) (hJ x yz))).mp hyz
    have xp := pos_of_mul_pos_left hx (hJ x yz)
    have yzpos := pos_of_mul_pos_right hx (hp x)
    exact mul_pos (pos_mix hp hK xp (pos_of_mul_pos_left yzpos (hL ..)))
      (pos_mix hp hL xp (pos_of_mul_pos_right yzpos (hK ..)))
  have qs : ∑ yz, q yz = 1 := by
    simp only [q, Fintype.sum_prod_type, ← Finset.mul_sum, mix_total h1 l1, mul_one,
      mix_total h1 k1]
  have hnKL := log_sum (mix p J) q hn (fun yz => mul_nonneg (kn _) (ln _)) hab
  rw [mix_total h1 j1, qs] at hnKL
  have hkln : 0 ≤ divNat (mix p J) q := by simpa [term] using hnKL
  calc
    info p J ≤ info p J + divNat (mix p J) q := le_add_of_nonneg_right hkln
    _ = _ := to_reference p J q
    _ = info p K + info p L := by
      unfold info
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : p x = 0
      · simp [hx]
      rw [← mul_add]
      congr 1
      have xpos := lt_of_le_of_ne (hp x) (Ne.symm hx)
      have ht (y : κ) (z : υ) : term (J x (y,z)) (q (y,z)) =
          L x z * term (K x y) (mix p K y) + K x y * term (L x z) (mix p L z) :=
        term_prod (hK x y) (hL x z) (pos_mix hp hK xpos) (pos_mix hp hL xpos)
      simp only [divNat, Fintype.sum_prod_type, ht, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum,l1,k1,one_mul]

def Out : Nat → Type
  | 0 => Unit
  | n+1 => Option (Bool × Out n)

noncomputable instance outFintype (n : Nat) : Fintype (Out n) :=
  match n with
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    have := outFintype n
    inferInstanceAs (Fintype (Option (Bool × Out n)))

def word : (n : Nat) → Out n → Word
  | 0, _ => []
  | _+1, none => []
  | n+1, some (b,y) => b :: word n y

def encode : (n : Nat) → Word → Out n
  | 0, _ => ()
  | _+1, [] => none
  | n+1, b :: w => some (b, encode n w)

theorem encode_word (n : Nat) (y : Out n) : encode n (word n y) = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases y with
    | none => rfl
    | some z => rcases z with ⟨b,w⟩; simp only [word, encode, ih]; rfl

theorem word_encode (n : Nat) (w : Word) (h : w.length ≤ n) : word n (encode n w) = w := by
  induction n generalizing w with
  | zero => cases w <;> simp_all [word]
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons b w => simp only [encode, word, ih w (by simpa using h)]

theorem word_len (n : Nat) (y : Out n) : (word n y).length ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases y with
    | none => exact Nat.zero_le _
    | some z => exact Nat.succ_le_succ (ih z.2)

theorem sum_out (n : Nat) (f : Word → ℝ) :
    (∑ y : Out n, f (word n y)) = sumWords n f := by
  induction n generalizing f with
  | zero => change (∑ _ : Unit, f []) = f []; simp
  | succ n ih =>
    change (∑ y : Option (Bool × Out n), f (word (n+1) y)) = _
    simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, word, sumWords]
    rw [ih (fun u => f (false :: u)), ih (fun u => f (true :: u))]
    ring

def Krow (d r : ℝ) {n : ℕ} (x : Raw n) (y : Out n) := row d r (List.ofFn x) (word n y)

theorem Krow_total {d r : ℝ} (hdr : d+r=1) {n : ℕ} (x : Raw n) :
    ∑ y, Krow d r x y = 1 := by
  rw [show (∑ y, Krow d r x y) = sumWords n (row d r (List.ofFn x)) from sum_out n _]
  simpa only [List.length_ofFn] using row_normalized d r hdr (List.ofFn x)

theorem info_row (d r : ℝ) {n : ℕ} (p : Raw n → ℝ) :
    info p (Krow d r) = mutualInfoBits d r p * Real.log 2 := by
  have hn : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [mutualInfoBits_eq_expectedLogRatio]
  unfold info expectedLogRatio
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_assoc]
  congr 1
  unfold divNat
  have h := sum_out n (fun y => term (row d r (List.ofFn x) y) (outputMass d r p y))
  rw [show (∑ y, term (Krow d r x y) (mix p (Krow d r) y)) =
    sumWords n (fun y => term (row d r (List.ofFn x) y) (outputMass d r p y)) from h]
  rw [← expect_mul_right, ← sum_row_mul]
  simp only [List.length_ofFn]
  congr 1
  funext y
  unfold bits term
  field_simp

def join (n m : ℕ) (yz : Out n × Out m) : Out (n+m) :=
  encode (n+m) (word n yz.1 ++ word m yz.2)

theorem data_join {n m : ℕ} (a : Out n) (b : Out m) (y : Out (n+m)) :
    join n m (a,b) = y ↔ word n a ++ word m b = word (n+m) y := by
  let z := word n a ++ word m b
  have hz : z.length ≤ n+m := by simpa [z] using Nat.add_le_add (word_len n a) (word_len m b)
  constructor
  · intro h
    exact (word_encode (n+m) z hz).symm.trans (congrArg (word (n+m)) h)
  · intro h
    exact (congrArg (encode (n+m)) h).trans (encode_word (n+m) y)

theorem push_row (d r : ℝ) {n m : ℕ} (x : Raw n) (t : Raw m) :
    Krow d r (Fin.append x t) =
      letI := Classical.decEq (Out (n+m))
      push (join n m) (fun yz => Krow d r x yz.1 * Krow d r t yz.2) := by
  classical
  funext y
  unfold Krow push
  simp only [List.ofFn_fin_append, row_append, List.length_ofFn, Fintype.sum_prod_type, data_join]
  rw [← sum_out n]
  apply Finset.sum_congr rfl
  intro u _
  rw [← sum_out m, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : word n u ++ word m v = word (n+m) y <;> simp [h]

private theorem info_equiv {α : Type*} [Fintype α] (e : α ≃ ι) (p : ι → ℝ)
    (K : ι → κ → ℝ) :
    info (fun i => p (e i)) (fun i => K (e i)) = info p K := by
  have h : mix (fun i => p (e i)) (fun i => K (e i)) = mix p K := by
    funext y
    exact e.sum_comp (fun i => p i * K i y)
  simp only [info, h]
  exact e.sum_comp (fun i => p i * divNat (K i) (mix p K))

private theorem info_fst (p : ι × κ → ℝ) (K : ι → υ → ℝ) :
    info p (fun x => K x.1) = info (fun a => ∑ b, p (a,b)) K := by
  have h : mix p (fun x => K x.1) = mix (fun a => ∑ b, p (a,b)) K := by
    funext y
    simp only [mix, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [info, h, Fintype.sum_prod_type, Finset.sum_mul]

private theorem info_snd (p : ι × κ → ℝ) (L : κ → υ → ℝ) :
    info p (fun x => L x.2) = info (fun b => ∑ a, p (a,b)) L := by
  have h : mix p (fun x => L x.2) = mix (fun b => ∑ a, p (a,b)) L := by
    funext z
    simp only [mix, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [info, h, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Revealing the output split gives an upper bound by the sum of the two
segment mutual informations, for an arbitrary (possibly dependent) raw law. -/
theorem block_append_le (d r : ℝ) (hd : 0 ≤ d) (hr : 0 ≤ r) (hdr : d+r=1)
    {n m : ℕ} (p : Raw (n+m) → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) :
    mutualInfoBits d r p ≤ mutualInfoBits d r (fun x : Raw n => ∑ y : Raw m, p (Fin.append x y)) +
      mutualInfoBits d r (fun y : Raw m => ∑ x : Raw n, p (Fin.append x y)) := by
  classical
  let e := Fin.appendEquiv (α := Bool) n m
  let π := fun ab => p (e ab)
  let K := fun (ab : Raw n × Raw m) => Krow d r ab.1
  let L := fun (ab : Raw n × Raw m) => Krow d r ab.2
  let J := fun (ab : Raw n × Raw m) (yz : Out n × Out m) => K ab yz.1 * L ab yz.2
  have hK (ab : Raw n × Raw m) (y : Out n) : 0 ≤ K ab y := row_nonneg d r hd hr _ _
  have hL (ab : Raw n × Raw m) (z : Out m) : 0 ≤ L ab z := row_nonneg d r hd hr _ _
  have split : (fun ab => Krow d r (e ab)) = (fun ab => push (join n m) (J ab)) := by
    funext ab
    exact push_row d r ab.1 ab.2
  have bound : info p (Krow d r) ≤ info π K + info π L := calc
    _ = info π (fun ab => Krow d r (e ab)) := (info_equiv e p (Krow d r)).symm
    _ = _ := congrArg (info π) split
    _ ≤ info π J := info_push π J _ (fun ab => hp _) (fun ab yz => mul_nonneg (hK ..) (hL ..))
    _ ≤ _ := info_pair π K L (fun ab => hp _) ((e.sum_comp p).trans h1) hK hL
      (fun _ => Krow_total hdr _) (fun _ => Krow_total hdr _)
  rw [show info π K = _ from info_fst π (@Krow d r n),
      show info π L = _ from info_snd π (@Krow d r m), info_row, info_row, info_row,
      ← add_mul] at bound
  exact le_of_mul_le_mul_right bound (Real.log_pos (by norm_num))

end
end BDC.Subadditivity
