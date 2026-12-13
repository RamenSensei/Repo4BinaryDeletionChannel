import BDC.Localization
import BDC.ProbeMean
import BDC.Subadditivity

/-! Concrete finite masked windows for the unphased search in TIT V.3. -/
namespace BDC.MaskWindow
open BDC.Channel BDC.Information BDC.Localization BDC.Cuts

abbrev Site := Bool × Bool
abbrev Sites := List Site

def raw (s : Sites) : Word := s.map Prod.fst

def trace (s : Sites) : Word := s.filterMap fun p => if p.2 then some p.1 else none

def sites {n : Nat} (x mask : Raw n) : Sites := List.ofFn fun i => (x i, mask i)

def cnt (s : Sites) (t : Nat) : Nat := (trace (s.take t)).length

theorem trace_append (a b : Sites) : trace (a++b) = trace a ++ trace b := List.filterMap_append

theorem trace_length (s : Sites) : (trace s).length ≤ s.length := List.length_filterMap_le .. 

theorem trace_le_prefix (s : Sites) (t : Nat) : (trace (s.take t)).length ≤ (trace s).length := by
  conv_rhs => rw [← s.take_append_drop t,trace_append]
  simp

theorem count_le (s : Sites) (j : Nat) : cnt s j ≤ j :=
  (trace_length _).trans (List.length_take_le j _)

theorem count_append (s : Sites) (a b : Nat) :
    cnt s (a+b) = cnt s a + (trace ((s.drop a).take b)).length := by
  simp only [cnt,List.take_add,trace_append,List.length_append]

theorem count_mono {a b : Nat} (h : a ≤ b) (s : Sites) : cnt s a ≤ cnt s b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [count_append]; omega

/-- The subword seen at the actual survivor endpoints is the trace of the
actual probe. -/
theorem true_fragment (s : Sites) {a b : Nat} (h : a ≤ b) :
    fragment (trace s) (cnt s b) (cnt s b - cnt s a) = trace ((s.drop a).take (b-a)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have split : trace s = trace (s.take a) ++ trace ((s.drop a).take k) ++ trace (s.drop (a+k)) := by
    rw [← trace_append,← trace_append]
    congr 1
    rw [← List.take_add,List.take_append_drop]
  rw [count_append]
  unfold fragment
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right]
  conv_lhs => rw [split,List.append_assoc]
  simp [cnt]

/-- Every deletion decision is independently weighted by d or r. -/
noncomputable def maskWeight {n : Nat} (d r : ℝ) (b : Raw n) : ℝ :=
  ∏ i, if b i then r else d

noncomputable def maskLaw {n : Nat} (π : Raw n → ℝ) (d r : ℝ) (z : Raw n × Raw n) : ℝ :=
  π z.1 * maskWeight d r z.2

theorem mask_dot {n : Nat} (d r : ℝ) (x : Raw n) (f : Word → ℝ) :
    ∑ b, maskWeight d r b * f (trace (sites x b)) = expect d r (List.ofFn x) f := by
  induction n generalizing f with
  | zero => simp [maskWeight,sites,trace,expect]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp
      (fun b => maskWeight d r b * f (trace (sites x b))),Fintype.sum_prod_type,Fintype.sum_bool]
    have w (b : Bool) (t : Raw n) : maskWeight d r (Fin.cons b t) =
        (if b then r else d) * maskWeight d r t := by simp [maskWeight,Fin.prod_univ_succ]
    have tr (b : Bool) (t : Raw n) : trace (sites x (Fin.cons b t)) =
        if b then x 0 :: trace (sites (fun i => x i.succ) t) else trace (sites (fun i => x i.succ) t) := by
      cases b <;> simp [sites,trace,List.ofFn_succ]
    change (∑ b : Raw n, maskWeight d r (Fin.cons true b) * f (trace (sites x (Fin.cons true b)))) +
        (∑ b : Raw n, maskWeight d r (Fin.cons false b) * f (trace (sites x (Fin.cons false b)))) = _
    simp only [w,tr,↓reduceIte,Bool.false_eq_true,mul_assoc,
      ← Finset.mul_sum,List.ofFn_succ,expect,ih]
    rw [ih (fun i => x i.succ) (fun y => f (x 0 :: y))]
    ring

theorem mask_total (n : Nat) {d r : ℝ} (h : d+r=1) :
    ∑ b : Raw n, maskWeight d r b = 1 := by
  simpa only [mul_one,expect_const _ _ h] using mask_dot d r (fun _ : Fin n => false) (fun _ => 1)

noncomputable def gapOfReal (z : ℝ) (hz : 0 ≤ z) : Gap where
  lo := ⌊8*z⌋₊
  hi := ⌈8*z⌉₊
  rounded := ⌊z+1/2⌋₊
  le_ceil := by
    have := (Nat.floor_le (show 0 ≤ 8*z by positivity)).trans (Nat.le_ceil (8*z)); exact_mod_cast this
  ceil_le := Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one (8*z)).le)
  round_upper := by
    have h := Nat.floor_le (show 0 ≤ z+1/2 by linarith)
    have h' := Nat.lt_floor_add_one (8*z)
    have hh : ((8*⌊z+1/2⌋₊ : Nat):ℝ) < ((⌊8*z⌋₊ + 5:Nat):ℝ) := by push_cast; linarith
    have : 8*⌊z+1/2⌋₊ < ⌊8*z⌋₊+5 := by exact_mod_cast hh
    omega
  round_lower := Nat.ceil_le.mpr (by
    have := Nat.lt_floor_add_one (z+1/2)
    push_cast; linarith)

noncomputable def initialRadius (r : ℝ) (t : Nat) : Nat := ⌊r*t/100⌋₊
noncomputable def initialCenter (r : ℝ) (t : Nat) : Nat := ⌊r*t+1/2⌋₊
noncomputable def gapSites (r : ℝ) (J : Nat) : Nat := ⌈10*J/r⌉₊
def blocks (A J : Nat) := J / (8*A)
def width (A J : Nat) := A * blocks A J
noncomputable def endRaw (r : ℝ) (t J : Nat) := t - gapSites r J
noncomputable def startRaw (r : ℝ) (t A J : Nat) := endRaw r t J - width A J

theorem width_small (A J : Nat) : 8*width A J ≤ J := by
  simpa [width,blocks,mul_assoc,mul_comm,mul_left_comm] using Nat.div_mul_le_self J (8*A)

theorem expected_gap {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (J : Nat) :
    10*(J:ℝ) ≤ r*gapSites r J ∧ r*gapSites r J < 10*J+1 := by
  have lower := (div_le_iff₀ hr).mp (Nat.le_ceil (10*(J:ℝ)/r))
  have upper := Nat.ceil_lt_add_one (show 0 ≤ 10*(J:ℝ)/r by positivity)
  have := mul_lt_mul_of_pos_right upper hr
  rw [add_mul,div_mul_cancel₀ _ hr.ne',one_mul] at this
  exact ⟨by dsimp [gapSites]; linarith, by dsimp [gapSites]; linarith⟩

theorem probe_fits {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (t A J : Nat)
    (hj : J ≤ initialRadius r t) (hpos : 0 < J) :
    gapSites r J + width A J ≤ t := by
  have bound := Nat.floor_le (show 0 ≤ r*t/100 by positivity)
  have h : (J:ℝ) ≤ r*t/100 := (by exact_mod_cast hj : (J:ℝ) ≤ (initialRadius r t:ℝ)).trans bound
  have upper := (expected_gap hr hr1 J).2
  have gaplt := Nat.ceil_lt_add_one (show 0 ≤ 10*(J:ℝ)/r by positivity)
  have jsmall : 10*(J:ℝ)/r ≤ (t:ℝ)/10 := (div_le_iff₀ hr).mpr (by nlinarith)
  have jsmall' : (J:ℝ) ≤ (t:ℝ)/100 := by nlinarith [mul_le_mul_of_nonneg_right hr1 (Nat.cast_nonneg (α:=ℝ) t)]
  have wsmall : (8:ℝ)*width A J ≤ J := by exact_mod_cast width_small A J
  have jpos : (1:ℝ) ≤ J := by exact_mod_cast hpos
  change ⌈10*(J:ℝ)/r⌉₊ + width A J ≤ t
  exact_mod_cast (show ((⌈10*(J:ℝ)/r⌉₊:ℝ) + (width A J:ℝ)) ≤ t by linarith)

noncomputable def plan (d r α : ℝ) (hr : 0 ≤ r) (Q : Word → ℝ)
    (t A : Nat) (x y : Word) : Plan where
  trace := y
  test := fun J candidate => @decide (BDC.Probe.Passes d r α Q (blocks A J)
    ((x.drop (startRaw r t A J)).take (width A J)) candidate) (Classical.propDecidable _)
  gap := fun J => gapOfReal (r*gapSites r J) (mul_nonneg hr (Nat.cast_nonneg _))
  maxLen := width A

noncomputable def truth (r : ℝ) (t A : Nat) (s : Sites) : Truth where
  cut := cnt s t
  left := fun J => cnt s (startRaw r t A J)
  right := fun J => cnt s (endRaw r t J)

theorem geometry (d r α : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (Q : Word → ℝ)
    (t A floor : Nat) (s : Sites) :
    Geometry (plan d r α hr.le Q t A (raw s) (trace s)) (truth r t A s) t floor (initialRadius r t) where
  actual_le := count_le s t
  actual_trace := trace_le_prefix s t
  probe_short := fun J _ _ => width_small A J
  gap_far := by
    intro J _ _
    apply Nat.le_floor
    have := (expected_gap hr hr1 J).1
    push_cast; linarith
  right_in_prefix := fun J _ _ => count_mono (Nat.sub_le ..) s
  trace_short := by
    intro J act hj
    have fit := probe_fits hr hr1 t A J hj (by omega)
    have hlen : startRaw r t A J + width A J = endRaw r t J := by
      dsimp [startRaw,endRaw]; omega
    have eq := count_append s (startRaw r t A J) (width A J)
    rw [hlen] at eq
    change cnt s (endRaw r t J) - cnt s (startRaw r t A J) ≤ width A J
    rw [eq]
    exact (by have := (trace_length ((s.drop (startRaw r t A J)).take (width A J))).trans
                        (List.length_take_le (width A J) _); omega)


open BDC.Cylinders (Stationary Family mass)
open BDC.Source BDC.Rate

noncomputable def maskAvg {n : Nat} (d r : ℝ) (x : Raw n) (F : Sites → ℝ) : ℝ :=
  ∑ b, maskWeight d r b * F (sites x b)

noncomputable def E (d r : ℝ) (P : Family) (n : Nat) (F : Sites → ℝ) : ℝ :=
  ∑ x, marginal P n x * maskAvg d r x F

theorem sites_append {a b : Nat} (x u : Raw a) (y v : Raw b) :
    sites (Fin.append x y) (Fin.append u v) = sites x u ++ sites y v := by
  unfold sites
  rw [← List.ofFn_fin_append]
  congr 1; funext i
  exact Fin.addCases (fun z => by simp) (fun z => by simp) i

theorem maskWeight_append {a b : Nat} (d r : ℝ) (u : Raw a) (v : Raw b) :
    maskWeight d r (Fin.append u v) = maskWeight d r u * maskWeight d r v := by
  unfold maskWeight; rw [Fin.prod_univ_add]; simp

theorem sum_pair {n m : ℕ} (f : Raw (n+m) → ℝ) :
    ∑ t, f t = ∑ u : Raw n, ∑ v : Raw m, f (Fin.append u v) :=
  ((Fin.appendEquiv n m).sum_comp f).symm.trans (Fintype.sum_prod_type ..)

theorem maskAvg_append {a b : Nat} (d r : ℝ) (x : Raw a) (y : Raw b) (F : Sites → ℝ) :
    maskAvg d r (Fin.append x y) F =
      maskAvg d r x (fun xu => maskAvg d r y (fun yv => F (xu++yv))) := by
  unfold maskAvg
  rw [sum_pair]
  simp only [sites_append, maskWeight_append,Finset.mul_sum,mul_assoc]

theorem sites_len {n : Nat} (x b : Raw n) : (sites x b).length = n := List.length_ofFn

theorem E_drop (d r : ℝ) (hdr : d+r=1) (P : Family) (hp : Stationary P)
    (a b : Nat) (F : Sites → ℝ) :
    E d r P (a+b) (fun s => F (s.drop a)) = E d r P b F := by
  unfold E
  rw [sum_pair,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  have one (x : Raw a) : maskAvg d r (Fin.append x y) (fun s => F (s.drop a)) = maskAvg d r y F := by
    rw [maskAvg_append]
    unfold maskAvg
    have drop (u : Raw a) (v : Raw b) : (sites x u ++ sites y v).drop a = sites y v := by
      conv_lhs => arg 1; rw [← sites_len x u]
      simp
    simp only [drop, ← Finset.sum_mul, mask_total _ hdr, one_mul]
  simp only [one, ← Finset.sum_mul, marginal, List.ofFn_fin_append, sum_prefix P hp]

theorem E_take_of_suffix (d r : ℝ) (hdr : d+r=1) (P : Family)
    (hp : ∀ (l : Nat) (u : Word), ∑ z : Raw l, BDC.Cylinders.mass P (u++List.ofFn z)=BDC.Cylinders.mass P u)
    (a b : Nat) (F : Sites → ℝ) :
    E d r P (a+b) (fun s => F (s.take a)) = E d r P a F := by
  unfold E
  rw [sum_pair]
  apply Finset.sum_congr rfl
  intro x _
  have one (y : Raw b) : maskAvg d r (Fin.append x y) (fun s => F (s.take a)) = maskAvg d r x F := by
    rw [maskAvg_append]
    unfold maskAvg
    have take (u : Raw a) (v : Raw b) : (sites x u ++ sites y v).take a = sites x u := by
      conv_lhs => arg 1; rw [← sites_len x u]
      simp
    simp only [take, ← Finset.sum_mul, mask_total _ hdr, one_mul]
  simp only [one,← Finset.sum_mul,marginal,List.ofFn_fin_append,hp]

theorem E_take (d r : ℝ) (hdr : d+r=1) (P : Family) (hp : Stationary P) (a b : Nat) (F : Sites → ℝ) :
    E d r P (a+b) (fun s => F (s.take a)) = E d r P a F := E_take_of_suffix d r hdr P (sum_suffix P hp) a b F

/-- Joint law of a deterministic raw subwindow and its masks. Both edge
regions are marginalized in the independent-mask stationary law. -/
theorem subwindow (d r : ℝ) (hdr : d+r=1) (P : Family) (hp : Stationary P)
    (n a b : Nat) (h : a+b ≤ n) (F : Sites → ℝ) :
    E d r P n (fun s => F ((s.drop a).take b)) = E d r P b F := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc,E_drop d r hdr P hp a (b+k) (fun s => F (s.take b)),E_take d r hdr P hp]

theorem E_length (d r : ℝ) (P : Family) (hp : Stationary P) (n : Nat) (f : Nat → ℝ) :
    E d r P n (fun s => f (trace s).length) = countExpect d r n f := by
  unfold E
  have one (x : Raw n) : maskAvg d r x (fun s => f (trace s).length) = countExpect d r n f := by
    unfold maskAvg
    rw [mask_dot d r x (fun y => f y.length),expect_length]
    simp
  simp only [one,← Finset.sum_mul,marginal_total P hp, one_mul]

theorem event_mass {n : Nat} (d r : ℝ) (P : Family) (A : Sites → Prop) :
    mass (maskLaw (marginal P n) d r) (fun z => A (sites z.1 z.2)) =
      E d r P n (fun s => @ite ℝ (A s) (Classical.propDecidable _) 1 0) := by
  classical
  unfold Localization.mass E maskAvg maskLaw
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : A (sites x b) <;> simp [h]

end BDC.MaskWindow
