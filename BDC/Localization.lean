import BDC.Edits

/-! TIT Section V, dyadic search and entropy consequences. Work on a finite
window, so arbitrary raw/mask correlations can be described by a finite table. -/
namespace BDC.Localization

open BDC.Cuts

/-- Raw-dependent tests and the *observed* unmarked trace. The true cut and
probe endpoints do not occur in the estimator. -/
structure Plan where
  trace : List Bool
  test : Nat → List Bool → Bool
  gap : Nat → Gap
  maxLen : Nat → Nat

def update (P : Plan) (t J c : Nat) : Nat :=
  stage P.trace (P.test J) c J (P.maxLen J) t (P.gap J)

def finish (P : Plan) (t floor : Nat) (J c : Nat) : Nat :=
  if floor < J then finish P t floor (J/2) (update P t J c) else c
termination_by J
decreasing_by omega

private theorem update_bounded (P : Plan) (t J c : Nat) (hc : c ≤ t) :
    update P t J c ≤ t := by
  unfold update stage
  split <;> simp_all

theorem finish_bounded (P : Plan) (t floor J c : Nat) (hc : c ≤ t) :
    finish P t floor J c ≤ t := by
  rw [finish]
  split
  · exact finish_bounded _ _ _ _ _ (update_bounded _ _ _ _ hc)
  · exact hc
termination_by J
decreasing_by omega

private theorem finish_motion (P : Plan) (t floor J c : Nat) (hc : c ≤ t) :
    Close (finish P t floor J c) c (6*J) := by
  rw [finish]
  split
  · have ⟨hl,hu⟩ := finish_motion P t floor (J/2) (update P t J c) (update_bounded _ _ _ _ hc)
    have hm : Close (update P t J c) c (2*J+1) := stage_motion hc
    obtain ⟨hm₁,hm₂⟩ := hm
    constructor <;> omega
  · constructor <;> omega
termination_by J
decreasing_by omega

/-- Ground truth, used solely for analysis. Each probe trace is [left J,right J). -/
structure Truth where
  cut : Nat
  left : Nat → Nat
  right : Nat → Nat

/-- Primitive witnesses from the finite outward side: excessive gap error,
empty probe, failed genuine test, or a passing disjoint finite-exterior word. -/
def Bad (P : Plan) (z : Truth) (J : Nat) : Prop :=
  ¬(8*(z.cut-z.right J) ≤ (P.gap J).lo + J ∧
    (P.gap J).hi ≤ 8*(z.cut-z.right J) + J ∧
    z.left J < z.right J ∧
    P.test J (fragment P.trace (z.right J) (z.right J-z.left J)) = true ∧
    ¬exteriorHit P.trace (P.test J) (z.left J) (z.right J) z.cut J (P.maxLen J))

/-- Deterministic facts about lengths and raw probe placement. -/
structure Geometry (P : Plan) (z : Truth) (t floor J₀ : Nat) : Prop where
  actual_le : z.cut ≤ t
  actual_trace : z.cut ≤ P.trace.length
  probe_short : ∀ J, floor < J → J ≤ J₀ → 8 * P.maxLen J ≤ J
  gap_far : ∀ J, floor < J → J ≤ J₀ → 80 * J ≤ (P.gap J).lo
  right_in_prefix : ∀ J, floor < J → J ≤ J₀ → z.right J ≤ z.cut
  trace_short : ∀ J, floor < J → J ≤ J₀ → z.right J - z.left J ≤ P.maxLen J

/-- Before the first bad stage all updates succeed. If one fails, later
uncontrolled motions add at most six times that radius. -/
theorem first_failure (P : Plan) (z : Truth) (t floor J₀ J c : Nat)
    (geom : Geometry P z t floor J₀) (hj : J ≤ J₀) (hc : c ≤ t) (hclose : Close c z.cut J) :
    Close (finish P t floor J c) z.cut floor ∨
    ∃ k ≤ J, floor < k ∧ Bad P z k ∧ Close (finish P t floor J c) z.cut (7*k) := by
  classical
  by_cases active : floor < J
  · by_cases bad : Bad P z J
    · obtain ⟨hm₁,hm₂⟩ := finish_motion P t floor J c hc
      obtain ⟨hc₁,hc₂⟩ := hclose
      exact Or.inr ⟨J, le_rfl, active, bad, by constructor <;> omega⟩
    · obtain ⟨gl,gh,hn,ht,hf⟩ := Classical.byContradiction bad
      have hnext : Close (update P t J c) z.cut (J/2) :=
        stage_halves (geom.probe_short _ active hj) (geom.gap_far _ active hj)
          hclose gl gh hn (geom.right_in_prefix _ active hj) geom.actual_trace geom.actual_le
          (geom.trace_short _ active hj) ht hf
      rw [finish, if_pos active]
      rcases first_failure P z t floor J₀ (J/2) _ geom (by omega)
        (update_bounded _ _ _ _ hc) hnext with h | ⟨k,hk,hf,hb,hc'⟩
      · exact Or.inl h
      · exact Or.inr ⟨k,by omega,hf,hb,hc'⟩
  · rw [finish, if_neg active]
    obtain ⟨hl,hu⟩ := hclose
    exact Or.inl (by constructor <;> omega)
termination_by J
decreasing_by omega

def errorSize (i j : Nat) : Nat := i-j + (j-i)

private theorem close_iff (i j k : Nat) : Close i j k ↔ errorSize i j ≤ k := by
  unfold Close errorSize; omega

/-- Probability of an event on a finite sample space, usable also after
conditioning on a supported opposite-side core. -/
noncomputable def mass {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (A : Ω → Prop) : ℝ := by
  classical exact ∑ x, if A x then w x else 0

private theorem geom_tail {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) (m n : Nat) :
    ∑ i ∈ Finset.Ico m n, ρ^i ≤ ρ^m / (1-ρ) := by
  by_cases h : m ≤ n
  · rw [geom_sum_Ico hr.ne h]
    rw [show (ρ^n-ρ^m)/(ρ-1) = (ρ^m-ρ^n)/(1-ρ) by rw [← neg_div_neg_eq]; congr 1 <;> ring]
    exact div_le_div_of_nonneg_right (by have := pow_nonneg hρ n; linarith) (by linarith)
  · simp [Finset.Ico_eq_empty_of_le (by omega : n ≤ m), div_nonneg (pow_nonneg hρ _) (by linarith : 0 ≤ 1-ρ)]

/-- The probability of a failed earlier search is never used to condition a
later test. The hypotheses bound unconditional primitive events on the specified
finite law. Taking that law conditional on a supported core yields the same
estimate whenever its primitive probabilities satisfy the displayed bounds. -/
theorem exponential_error {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (P : Ω → Plan) (z : Ω → Truth)
    (t floor J₀ c : Nat) (hc : c ≤ t) (geom : ∀ x, Geometry (P x) (z x) t floor J₀)
    {A B ρ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (coarse : mass w (fun x => ¬Close c (z x).cut J₀) ≤ A * ρ^t)
    (primitive : ∀ j, floor < j → j ≤ J₀ → mass w (fun x => Bad (P x) (z x) j) ≤ B * ρ^j)
    (m : Nat) :
    mass w (fun x => floor + 7*m < errorSize (finish (P x) t floor J₀ c) (z x).cut) ≤
      (A + B/(1-ρ)) * ρ^m := by
  classical
  let S := Finset.Ico (max m (floor+1)) (J₀+1)
  let wrong (x : Ω) := floor+7*m < errorSize (finish (P x) t floor J₀ c) (z x).cut
  let initial (x : Ω) := ¬Close c (z x).cut J₀
  let coarseCase (x : Ω) := m ≤ t ∧ initial x
  have inc (x : Ω) (h : wrong x) :
      coarseCase x ∨ ∃ j ∈ S, Bad (P x) (z x) j := by
    have hh := finish_bounded (P x) t floor J₀ c hc
    have zz := (geom x).actual_le
    by_cases hinit : Close c (z x).cut J₀
    · rcases first_failure _ _ _ _ _ _ _ (geom x) le_rfl hc hinit with ok | ⟨j,hj,hf,hb,he⟩
      · have := (close_iff ..).mp ok
        dsimp [wrong] at h; omega
      · have := (close_iff ..).mp he
        exact Or.inr ⟨j, Finset.mem_Ico.mpr ⟨by dsimp [wrong] at h; omega, by omega⟩, hb⟩
    · exact Or.inl ⟨by dsimp [wrong,errorSize] at h; omega,hinit⟩
  have unionBound : mass w wrong ≤ mass w coarseCase + ∑ j ∈ S, mass w (fun x => Bad (P x) (z x) j) := by
    unfold mass
    rw [Finset.sum_comm (s := S), ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have allpos : ∀ j : Nat, 0 ≤ (if Bad (P x) (z x) j then w x else 0) := by
      intro j; split <;> first | exact hw x | rfl
    have pos := Finset.sum_nonneg (s := S) (fun j _ => allpos j)
    by_cases hx : wrong x
    · rcases inc x hx with hi | ⟨j,hj,hb⟩
      · simp only [hx, hi, ↓reduceIte]; linarith
      · have one := Finset.single_le_sum (fun j (_ : j ∈ S) => allpos j) hj
        simp only [hb, ↓reduceIte] at one
        simp only [hx, ↓reduceIte]
        split <;> linarith [hw x]
    · simp only [hx, ↓reduceIte]
      split <;> linarith [hw x]
  have bd0 : mass w coarseCase ≤ A * ρ^m := by
    by_cases hmt : m ≤ t
    · change mass w (fun x => m ≤ t ∧ initial x) ≤ _
      simp only [hmt, true_and]
      exact coarse.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ hr.le hmt) hA)
    · simp [mass, coarseCase, hmt, mul_nonneg hA (pow_nonneg hρ m)]
  have bdS : ∑ j ∈ S, mass w (fun x => Bad (P x) (z x) j) ≤ B * (ρ^m / (1-ρ)) := by
    calc
      _ ≤ ∑ j ∈ S, B * ρ^j := Finset.sum_le_sum (fun j hj => by
        obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
        exact primitive j (by omega) (by omega))
      _ = B * ∑ j ∈ S, ρ^j := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ((geom_tail hρ hr _ _).trans
        (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hρ hr.le (Nat.le_max_left ..)) (by linarith))) hB
  exact unionBound.trans ((add_le_add bd0 bdS).trans_eq (by ring))


/-- A tail on thresholds floor+7m bounds the mean uniformly over finite windows. -/
theorem mean_of_tail {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (E : Ω → Nat) (t floor : Nat)
    (hE : ∀ x, E x ≤ t) {D ρ : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (htail : ∀ m : Nat, mass w (fun x => floor+7*m < E x) ≤ D*ρ^m) :
    ∑ x, w x * E x ≤ (floor : ℝ) + 7 * D / (1-ρ) := by
  classical
  let S := Finset.range (t+1)
  have covers (x : Ω) : (E x : ℝ) ≤ floor + 7 * ∑ m ∈ S, (if floor+7*m < E x then (1:ℝ) else 0) := by
    let k := (E x-floor+6)/7
    have low : E x ≤ floor+7*k := by dsimp [k]; omega
    have sub : Finset.range k ⊆ S := by
      apply Finset.range_mono
      dsimp [k]; have := hE x; omega
    have hk : ∑ m ∈ Finset.range k, (if floor+7*m < E x then (1:ℝ) else 0) = k := by
      have hh (m : Nat) (hm : m ∈ Finset.range k) : floor+7*m < E x := by
        have := Finset.mem_range.mp hm
        dsimp [k] at this
        omega
      simp [Finset.sum_congr rfl (fun m (hm : m ∈ Finset.range k) => if_pos (hh m hm))]
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m => if floor+7*m < E x then (1:ℝ) else 0)
      sub (fun i _ _ => by split <;> norm_num)
    rw [hk] at hs
    have cast : (E x : ℝ) ≤ floor + 7*(k:ℝ) := by exact_mod_cast low
    linarith
  calc
    _ ≤ ∑ x, w x * (floor + 7 * ∑ m ∈ S, (if floor+7*m < E x then (1:ℝ) else 0)) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (covers x) (hw x))
    _ = floor + 7 * ∑ m ∈ S, mass w (fun x => floor+7*m < E x) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]
      congr 1
      unfold mass
      rw [Finset.sum_comm (s := S), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_left_comm, Finset.mul_sum (a := w x)]
      simp [mul_ite]
      apply Finset.sum_congr rfl; intro m _
      by_cases hh : floor+7*m < E x <;> simp [hh]
    _ ≤ floor + 7 * (D * (1/(1-ρ))) := by
      apply add_le_add (le_refl _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _ ≤ ∑ m ∈ S, D*ρ^m := Finset.sum_le_sum (fun m _ => htail m)
        _ = D * ∑ m ∈ S, ρ^m := (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [S] using geom_tail hρ hr 0 (t+1)) hD
    _ = _ := by ring

/-- Finite Kraft bound for the reference 2^(-|i-j|)/3, uniformly over the
true-cut range and the estimated center. -/
private theorem two_sided_sum (n j : Nat) :
    ∑ i ∈ Finset.range n, (1/2:ℝ)^errorSize i j ≤ 3 - (1/2:ℝ)^j := by
  induction n generalizing j with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n := j)
    linarith
  | succ n ih =>
    cases j with
    | zero =>
      simp only [errorSize, Nat.sub_zero, Nat.zero_sub, Nat.add_zero, pow_zero]
      have h := geom_sum_mul_neg (1/2:ℝ) (n+1)
      have := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (n+1)
      linarith
    | succ j =>
      rw [Finset.sum_range_succ']
      simp only [errorSize, Nat.succ_sub_succ_eq_sub, Nat.zero_sub, Nat.sub_zero, Nat.zero_add]
      have h := ih j
      dsimp [errorSize] at h
      rw [pow_succ]
      linarith

noncomputable def geometricRef (i j : Nat) : ℝ := (1/2:ℝ)^errorSize i j / 3

private theorem geometric_mass (n j : Nat) :
    ∑ i ∈ Finset.range n, geometricRef i j ≤ 1 := by
  simp only [geometricRef, div_eq_mul_inv, ← Finset.sum_mul]
  have h := two_sided_sum n j
  have hn := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) j
  linarith

private theorem log_geometric (i j : Nat) :
    Real.log (geometricRef i j) = -(errorSize i j : ℝ) * Real.log 2 - Real.log 3 := by
  rw [geometricRef, Real.log_div (by positivity) (by norm_num), Real.log_pow,
    one_div, Real.log_inv]; ring

/-- One atom of the relative-entropy comparison, written to handle zero
conditional mass with Lean's total real logarithm. -/
private theorem gibbs_term {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) (hq : 0 < q) :
    -a*(Real.log a-Real.log b) ≤ -a*Real.log q + b*q-a := by
  rcases ha.eq_or_lt with he | hap
  · rw [← he]; simp [mul_nonneg hb hq.le]
  have hbp := lt_of_lt_of_le hap hab
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hbp hq) hap)
  rw [Real.log_div (mul_pos hbp hq).ne' hap.ne', Real.log_mul hbp.ne' hq.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h ha
  simp only [sub_mul, div_mul_cancel₀ _ hap.ne', one_mul] at hh
  linarith

/-- H(C | O) in bits, from a finite joint table of observations and cut
indices. Each observation has its own mass and its own estimator center. -/
noncomputable def conditionalCutEntropy {O : Type*} [Fintype O]
    (p : O → Nat → ℝ) (n : Nat) : ℝ :=
  (∑ o, ∑ i ∈ Finset.range n,
    -(p o i) * (Real.log (p o i) - Real.log (∑ j ∈ Finset.range n, p o j))) / Real.log 2

theorem conditional_entropy_of_mean {O : Type*} [Fintype O]
    (p : O → Nat → ℝ) (n : Nat) (est : O → Nat) (hp : ∀ o i, 0 ≤ p o i)
    (h1 : ∑ o, ∑ i ∈ Finset.range n, p o i = 1) :
    conditionalCutEntropy p n ≤ Real.log 3 / Real.log 2 +
      ∑ o, ∑ i ∈ Finset.range n, p o i * (errorSize i (est o) : ℝ) := by
  let M (o : O) := ∑ i ∈ Finset.range n, p o i
  have hM (o : O) : 0 ≤ M o := Finset.sum_nonneg fun i _ => hp o i
  have single (o : O) :
      ∑ i ∈ Finset.range n, -(p o i)*(Real.log (p o i) - Real.log (M o)) ≤
      M o * Real.log 3 + (∑ i ∈ Finset.range n, p o i * (errorSize i (est o):ℝ)) * Real.log 2 := by
    have ht (i : Nat) (hi : i ∈ Finset.range n) :
        -(p o i)*(Real.log (p o i) - Real.log (M o)) ≤
        p o i * Real.log 3 + p o i * (errorSize i (est o) : ℝ) * Real.log 2 +
        M o * geometricRef i (est o) - p o i := by
      have hg := gibbs_term (hp o i) (hM o) (Finset.single_le_sum (fun j _ => hp o j) hi)
        (show 0 < geometricRef i (est o) by unfold geometricRef; positivity)
      rw [log_geometric] at hg
      linarith
    have summed := Finset.sum_le_sum ht
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at summed
    have massBound := mul_le_mul_of_nonneg_left (geometric_mass n (est o)) (hM o)
    change _ ≤ M o * _ + _ + _ - M o at summed
    linarith
  unfold conditionalCutEntropy
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
  rw [add_mul, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun o _ => single o)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, show ∑ o, M o = 1 from h1, one_mul] at hh
  exact hh


/-- Joint table for finite observations and the latent survivor count. Observation
can be (raw word, unmarked output); the mask itself need not be observable. -/
noncomputable def cutJoint {Ω O : Type*} [Fintype Ω] (w : Ω → ℝ)
    (observe : Ω → O) (cut : Ω → Nat) (o : O) (i : Nat) : ℝ :=
  mass w fun x => observe x = o ∧ cut x = i

theorem sum_joint {Ω O : Type*} [Fintype Ω] [Fintype O]
    (w : Ω → ℝ) (observe : Ω → O) (cut : Ω → Nat) (n : Nat) (hc : ∀ x, cut x < n)
    (f : O → Nat → ℝ) :
    ∑ o, ∑ i ∈ Finset.range n, cutJoint w observe cut o i * f o i =
      ∑ x, w x * f (observe x) (cut x) := by
  classical
  unfold cutJoint mass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun o (_ : o ∈ Finset.univ) => Finset.sum_comm (s := Finset.range n)), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have inner (o : O) : ∑ i ∈ Finset.range n, (if observe x = o ∧ cut x = i then w x else 0)*f o i =
      if observe x = o then w x * f o (cut x) else 0 := by
    by_cases h : observe x = o
    · simp [h, ite_mul, Finset.mem_range.mpr (hc x)]
    · simp [h]
  -- Use explicit cases to make the probability-event decidability irrelevant.
  trans ∑ o, (if observe x = o then w x * f o (cut x) else 0)
  · apply Finset.sum_congr rfl
    intro o _
    convert inner o using 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : observe x = o ∧ cut x = i <;> simp [h]
  · simp

/-- TIT (6), the probability-to-entropy step combined with a concrete dyadic
estimator. Under a conditional law w, the primitive bounds are required only
under that law. The probe reliability and conditional domination estimates
that produce these probabilities are separate obligations. -/
theorem old_cut_entropy_bound {Ω O : Type*} [Fintype Ω] [Fintype O]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (observe : Ω → O) (P : O → Plan) (z : Ω → Truth)
    (t floor J₀ c : Nat) (hc : c ≤ t) (geom : ∀ x, Geometry (P (observe x)) (z x) t floor J₀)
    {A B ρ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (coarse : mass w (fun x => ¬Close c (z x).cut J₀) ≤ A * ρ^t)
    (primitive : ∀ j, floor < j → j ≤ J₀ →
      mass w (fun x => Bad (P (observe x)) (z x) j) ≤ B * ρ^j) :
    conditionalCutEntropy (cutJoint w observe (fun x => (z x).cut)) (t+1) ≤
      Real.log 3 / Real.log 2 + (floor + 7*(A + B/(1-ρ))/(1-ρ)) := by
  classical
  let estimate (o : O) := finish (P o) t floor J₀ c
  let cut (x : Ω) := (z x).cut
  let p := cutJoint w observe cut
  have hc' (x : Ω) : cut x < t+1 := Nat.lt_succ_of_le (geom x).actual_le
  have hp (o : O) (i : Nat) : 0 ≤ p o i := by
    apply Finset.sum_nonneg
    intro x _
    split <;> first | exact hw x | rfl
  have total : ∑ o, ∑ i ∈ Finset.range (t+1), p o i = 1 := by
    simpa [p,h1] using sum_joint w observe cut (t+1) hc' (fun _ _ => 1)
  have he := conditional_entropy_of_mean p (t+1) estimate hp total
  have hsum := sum_joint w observe cut (t+1) hc' (fun o i => (errorSize i (estimate o):ℝ))
  have hs (x : Ω) : errorSize (cut x) (estimate (observe x)) = errorSize (estimate (observe x)) (cut x) := by
    unfold errorSize; omega
  rw [show (∑ o, ∑ i ∈ Finset.range (t+1), p o i * ↑(errorSize i (estimate o))) = _ from hsum] at he
  simp only [hs] at he
  apply he.trans
  apply add_le_add (le_refl _)
  refine mean_of_tail w hw h1 _ t floor ?_ (add_nonneg hA (div_nonneg hB (by linarith))) hρ hr ?_
  · intro x
    dsimp [errorSize, estimate, cut]
    have := (geom x).actual_le
    have := finish_bounded (P (observe x)) t floor J₀ c hc
    omega
  · exact exponential_error w hw (fun x => P (observe x)) z t floor J₀ c hc geom hA hB hρ hr coarse primitive


/-- Distribution after conditioning on an opposite-side core. -/
noncomputable def givenCore {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (W : Ω → Prop) (x : Ω) : ℝ := by
  classical exact if W x then w x / mass w W else 0

theorem givenCore_mass {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (W A : Ω → Prop) :
    mass (givenCore w W) A = mass w (fun x => W x ∧ A x) / mass w W := by
  classical
  rw [div_eq_mul_inv]
  conv_lhs => unfold mass
  conv_rhs => lhs; unfold mass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hw : W x <;> by_cases ha : A x <;> simp [hw, ha, givenCore, div_eq_mul_inv]

private theorem split_side {Ω S : Type*} [Fintype Ω] [Fintype S] (w : Ω → ℝ)
    (side : Ω → S) (W : Ω → Prop) (A : S → Prop) :
    mass w (fun x => W x ∧ A (side x)) =
      ∑ s, @ite ℝ (A s) (Classical.propDecidable _) (mass w (fun x => W x ∧ side x = s)) 0 := by
  classical
  unfold mass
  -- Lift the outer event through the finite sum, then exchange the two sums.
  calc
    _ = ∑ x, ∑ s, (if A s then (if W x ∧ side x = s then w x else 0) else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hw : W x
      · simp only [hw, true_and]
        have he (s : S) :
            (if A s then (if side x = s then w x else 0) else 0) =
            (if side x = s then (if A s then w x else 0) else 0) := by split_ifs <;> rfl
        simp_rw [he]; simp
      · simp [hw]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : A s <;> simp [h]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : W x ∧ side x = s <;> simp [hx]

/-- Cylinder comparisons on positive-probability side atoms transfer every
event measured entirely on that finite side, with a constant independent of
the mass of the conditioned core. -/
theorem rare_core_domination {Ω S : Type*} [Fintype Ω] [Fintype S]
    (w : Ω → ℝ) (W : Ω → Prop) (side : Ω → S) (A : S → Prop)
    (hp : 0 < mass w W) (K : ℝ)
    (hprod : ∀ s, mass w (fun x => W x ∧ side x = s) ≤
      K * mass w W * mass w (fun x => side x = s)) :
    mass (givenCore w W) (fun x => A (side x)) ≤ K * mass w (fun x => A (side x)) := by
  classical
  rw [givenCore_mass, div_le_iff₀ hp, split_side]
  have base := split_side w side (fun _ => True) A
  simp only [true_and] at base
  rw [base, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s _
  by_cases h : A s
  · simp only [h, ↓reduceIte]
    exact (hprod s).trans_eq (by ring)
  · simp [h]

/-- TIT (6), uniform in a positive-probability core W whenever the finite
outward observations satisfy the separated upper bound and the primitive
witnesses are measurable there. Earlier search successes have no role in either
side-measurability condition. -/
theorem rare_core_old_cut_entropy {Ω O S : Type*} [Fintype Ω] [Fintype O] [Fintype S]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (W : Ω → Prop) (hp : 0 < mass w W)
    (side : Ω → S) (observe : Ω → O) (P : O → Plan) (z : Ω → Truth)
    (t floor J₀ c : Nat) (hc : c ≤ t) (geom : ∀ x, Geometry (P (observe x)) (z x) t floor J₀)
    {A B K ρ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hr : ρ < 1)
    (hprod : ∀ s, mass w (fun x => W x ∧ side x = s) ≤
      K * mass w W * mass w (fun x => side x = s))
    (coarseSide : S → Prop) (badSide : Nat → S → Prop)
    (cmeas : ∀ x, (¬Close c (z x).cut J₀) ↔ coarseSide (side x))
    (bmeas : ∀ j, floor < j → j ≤ J₀ → ∀ x, Bad (P (observe x)) (z x) j ↔ badSide j (side x))
    (coarse : mass w (fun x => ¬Close c (z x).cut J₀) ≤ A * ρ^t)
    (primitive : ∀ j, floor < j → j ≤ J₀ →
      mass w (fun x => Bad (P (observe x)) (z x) j) ≤ B * ρ^j) :
    conditionalCutEntropy (cutJoint (givenCore w W) observe (fun x => (z x).cut)) (t+1) ≤
      Real.log 3 / Real.log 2 + (floor + 7*(K*A + K*B/(1-ρ))/(1-ρ)) := by
  classical
  apply old_cut_entropy_bound (givenCore w W) _ _ observe P z t floor J₀ c hc geom
    (mul_nonneg hK hA) (mul_nonneg hK hB) hρ hr
  · have eq := funext (fun x => propext (cmeas x))
    rw [eq] at coarse ⊢
    exact (rare_core_domination w W side coarseSide hp K hprod).trans
      ((mul_le_mul_of_nonneg_left coarse hK).trans_eq (by ring))
  · intro j hj hj'
    have h := primitive j hj hj'
    have eq := funext (fun x => propext (bmeas j hj hj' x))
    rw [eq] at h ⊢
    exact (rare_core_domination w W side (badSide j) hp K hprod).trans
      ((mul_le_mul_of_nonneg_left h hK).trans_eq (by ring))
  · intro x
    unfold givenCore
    split <;> first | exact div_nonneg (hw x) hp.le | rfl
  · have h := givenCore_mass w W (fun _ => True)
    simp only [and_true, div_self hp.ne'] at h
    simpa [mass] using h

end BDC.Localization
