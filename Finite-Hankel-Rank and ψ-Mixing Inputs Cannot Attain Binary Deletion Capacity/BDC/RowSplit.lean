import BDC.Localization
import BDC.Subadditivity

/-! TIT V.4, VI.A and VI.C. Finite entropy at the old unmarked seam.
The cut is the survivor count from the left piece. No boundary tag is sent. -/
namespace BDC.RowSplit

open BDC.Channel BDC.Information BDC.Localization BDC.Subadditivity

noncomputable def entropy {X : Type*} [Fintype X] (q : X → ℝ) : ℝ :=
  (∑ x, Real.negMulLog (q x)) / Real.log 2

theorem marginal_table {Ω O : Type*} [Fintype Ω] (q : Ω → ℝ)
    (obs : Ω → O) (cut : Ω → Nat) (N : Nat) (hc : ∀ x, cut x < N) (o : O) :
    ∑ i ∈ Finset.range N, cutJoint q obs cut o i = mass q (fun x => obs x = o) := by
  classical
  unfold cutJoint mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : obs x = o <;> simp [h, Finset.mem_range.mpr (hc x)]

private theorem atom_at {Ω O : Type*} [Fintype Ω] (q : Ω → ℝ) (obs : Ω → O) (cut : Ω → Nat)
    (inj : Function.Injective (fun x => (obs x, cut x))) (x : Ω) :
    cutJoint q obs cut (obs x) (cut x) = q x := by
  classical
  have eq (z : Ω) : obs z = obs x ∧ cut z = cut x ↔ z = x :=
    ⟨fun ⟨a,b⟩ => inj (Prod.ext a b), fun h => h ▸ ⟨rfl,rfl⟩⟩
  simp [cutJoint,mass,eq]

/-- If the visible output and the hidden index determine the full pair of
pieces, their entropy difference is exactly the conditional hidden-index entropy. -/
theorem hidden_index_entropy {Ω O : Type*} [Fintype Ω] [Fintype O]
    (q : Ω → ℝ) (obs : Ω → O) (cut : Ω → Nat) (N : Nat) (hc : ∀ x, cut x < N)
    (inj : Function.Injective (fun x => (obs x, cut x))) :
    conditionalCutEntropy (cutJoint q obs cut) N =
      entropy q - entropy (fun o => mass q (fun x => obs x = o)) := by
  classical
  let m := fun o => mass q (fun x => obs x = o)
  let jt := cutJoint q obs cut
  have top := sum_joint q obs cut N hc (fun o i => -(Real.log (jt o i) - Real.log (m o)))
  have rearrange (o : O) (i : Nat) :
      -(jt o i) * (Real.log (jt o i) - Real.log (∑ j ∈ Finset.range N, jt o j)) =
        jt o i * -(Real.log (jt o i) - Real.log (m o)) := by
    change -(jt o i) * (Real.log (jt o i) - Real.log (∑ j ∈ Finset.range N, cutJoint q obs cut o j)) = _
    rw [marginal_table q obs cut N hc o]
    dsimp [m]; ring
  have marg : (∑ x, q x * Real.log (m (obs x))) = ∑ o, m o * Real.log (m o) := by
    have expand (o : O) : m o * Real.log (m o) =
        ∑ x, (if obs x = o then q x * Real.log (m o) else 0) := by
      unfold m mass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : obs x = o <;> simp [h]
    simp_rw [expand]; rw [Finset.sum_comm]; simp
  unfold conditionalCutEntropy
  change (∑ o, ∑ i ∈ Finset.range N, -(jt o i) * (Real.log (jt o i) - Real.log (∑ j ∈ Finset.range N, jt o j))) / Real.log 2 = _
  change (∑ o, ∑ i ∈ Finset.range N, jt o i * -(Real.log (jt o i) - Real.log (m o))) = _ at top
  simp only [rearrange]
  rw [top]
  change (∑ x, q x * -(Real.log (cutJoint q obs cut (obs x) (cut x)) - Real.log (m (obs x)))) / Real.log 2 = _
  simp only [atom_at q obs cut inj, neg_sub, mul_sub, Finset.sum_sub_distrib,marg,entropy,
    Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

theorem entropy_product {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (q : Y → ℝ) (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1) :
    entropy (fun z : X × Y => p z.1 * q z.2) = entropy p + entropy q := by
  simp only [entropy, Fintype.sum_prod_type, Real.negMulLog_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hp, hq, one_mul]
  ring

/-- The probability of each ordinary unmarked row; the type indexes all words
up through its own input length. -/
noncomputable def rowEntropy {n : Nat} (d r : ℝ) (x : Raw n) : ℝ := entropy (Krow d r x)

def leftCount {n m : Nat} (z : Out n × Out m) : Nat := (word n z.1).length

theorem split_injective (n m : Nat) :
    Function.Injective (fun z : Out n × Out m => (join n m z, leftCount z)) := by
  rintro ⟨a,b⟩ ⟨c,e⟩ he
  have hj : join n m (a,b) = join n m (c,e) := congrArg Prod.fst he
  have hl : (word n a).length = (word n c).length := congrArg Prod.snd he
  have concat : word n a ++ word m b = word n c ++ word m e :=
    ((data_join a b _).mp hj).trans ((data_join c e _).mp rfl).symm
  have wa : word n a = word n c := by
    have h := congrArg (List.take (word n a).length) concat
    simpa [hl] using h
  have wb : word m b = word m e := List.append_cancel_left (wa ▸ concat)
  exact Prod.ext (by simpa only [encode_word] using congrArg (encode n) wa)
    (by simpa only [encode_word] using congrArg (encode m) wb)

/-- Joint distribution of the unmarked concatenation and the survivor count
from the left part, for a fixed raw word split. -/
noncomputable def seamTable {n m : Nat} (d r : ℝ) (x : Raw n) (z : Raw m) :
    Out (n+m) → Nat → ℝ :=
  cutJoint (fun t : Out n × Out m => Krow d r x t.1 * Krow d r z t.2) (join n m) leftCount

/-- The ordinary long-row entropy plus the uncertainty of its old cut equals
the sum of the two short-row entropies. -/
theorem row_entropy_split {n m : Nat} (d r : ℝ) (h1 : d+r=1) (x : Raw n) (z : Raw m) :
    rowEntropy d r (Fin.append x z) + conditionalCutEntropy (seamTable d r x z) (n+1) =
      rowEntropy d r x + rowEntropy d r z := by
  classical
  let p := fun t : Out n × Out m => Krow d r x t.1 * Krow d r z t.2
  have h := hidden_index_entropy p (join n m) leftCount (n+1)
    (fun t => Nat.lt_succ_of_le (word_len n t.1)) (split_injective n m)
  have he : (fun y => mass p (fun t => join n m t = y)) = Krow d r (Fin.append x z) := by
    rw [push_row]
    funext y
    unfold mass push
    apply Finset.sum_congr rfl
    intro t _
    by_cases hj : join n m t = y <;> simp [hj,p]
  rw [he, entropy_product _ _ (Krow_total h1 x) (Krow_total h1 z)] at h
  change _ + conditionalCutEntropy (cutJoint p (join n m) leftCount) (n+1) = _
  rw [h]; unfold rowEntropy; ring


/-- For nonnegative row tables, conditioning on the raw input means that
scaling the row by its raw mass scales its conditional entropy by that mass,
including at zero raw or output mass. -/
theorem conditional_entropy_mixture {X O : Type*} [Fintype X] [Fintype O]
    (π : X → ℝ) (u : X → O → Nat → ℝ) (N : Nat)
    (_hp : ∀ x, 0 ≤ π x) (hu : ∀ x o i, 0 ≤ u x o i) :
    conditionalCutEntropy (fun t : X × O => fun i => π t.1 * u t.1 t.2 i) N =
      ∑ x, π x * conditionalCutEntropy (u x) N := by
  classical
  have term (x : X) (o : O) (i : Nat) (hi : i ∈ Finset.range N) :
      -(π x * u x o i) * (Real.log (π x * u x o i) - Real.log (∑ j ∈ Finset.range N, π x * u x o j)) =
      π x * (-(u x o i) * (Real.log (u x o i) - Real.log (∑ j ∈ Finset.range N, u x o j))) := by
    by_cases hπ : π x = 0
    · simp [hπ]
    by_cases ht : u x o i = 0
    · simp [ht]
    have pos := lt_of_le_of_ne (hu x o i) (Ne.symm ht)
    have hv := lt_of_lt_of_le pos (Finset.single_le_sum (fun j (_ : j ∈ Finset.range N) => hu x o j) hi)
    rw [← Finset.mul_sum, Real.log_mul hπ ht, Real.log_mul hπ hv.ne']; ring
  unfold conditionalCutEntropy
  rw [Fintype.sum_prod_type, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [div_eq_mul_inv, ← mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  exact term x o

/-- Average old-row cut cost on realized edits. W is the pre-edit raw event,
and a fresh independent θ-coin thins this event. The upper bound charged to a
grid cell is θ P(W) D. In particular it uses no cut estimate for the new row. -/
theorem charge_old_row {X O : Type*} [Fintype X] [Fintype O]
    (π : X → ℝ) (u : X → O → Nat → ℝ) (W : X → Prop) (N : Nat)
    (hp : ∀ x, 0 ≤ π x) (hu : ∀ x o i, 0 ≤ u x o i) (hW : 0 < mass π W)
    {θ D : ℝ} (hθ : 0 ≤ θ)
    (hc : conditionalCutEntropy (fun t : X × O => fun i => givenCore π W t.1 * u t.1 t.2 i) N ≤ D) :
    (∑ x, @ite ℝ (W x) (Classical.propDecidable _) (θ * π x * conditionalCutEntropy (u x) N) 0) ≤
      θ * mass π W * D := by
  classical
  have hg (x : X) : 0 ≤ givenCore π W x := by
    unfold givenCore; split <;> first | exact div_nonneg (hp x) hW.le | rfl
  rw [conditional_entropy_mixture _ _ _ hg hu] at hc
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (mul_nonneg hθ hW.le))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hw : W x
  · simp [givenCore,hw]
    apply le_of_eq
    field_simp [hW.ne']
  · simp [givenCore,hw]


noncomputable def crossEntropy (d r : ℝ) (Q : Word → ℝ) (x : Word) : ℝ :=
  expect d r x (fun y => -bits (Q y))

private theorem expect_neg (d r : ℝ) (x : Word) (f : Word → ℝ) :
    expect d r x (fun y => -f y) = -expect d r x f := by
  induction x generalizing f with
  | nil => rfl
  | cons b x ih => simp only [expect,ih]; ring

/-- Connect the word-indexed score to the finite unmarked entropy. -/
theorem rowScore_as_entropy {n : Nat} (d r : ℝ) (Q : Word → ℝ) (x : Raw n) :
    rowScore d r Q (List.ofFn x) = crossEntropy d r Q (List.ofFn x) - rowEntropy d r x := by
  have he : rowEntropy d r x =
      -expect d r (List.ofFn x) (fun y => bits (row d r (List.ofFn x) y)) := by
    unfold rowEntropy entropy Krow
    rw [sum_out n (fun y => Real.negMulLog (row d r (List.ofFn x) y)), ← sum_row_mul]
    simp only [List.length_ofFn]
    have smul (k : ℕ) (f : Word → ℝ) (c : ℝ) :
        sumWords k (fun y => f y*c) = sumWords k f * c := by
      induction k generalizing f with
      | zero => rfl
      | succ k ih => simp only [sumWords,ih]; ring
    rw [div_eq_mul_inv, ← smul]
    have hn (k : ℕ) (f : Word → ℝ) : -sumWords k f = sumWords k (fun y => -f y) := by
      induction k generalizing f with
      | zero => rfl
      | succ k ih => simp only [sumWords,← ih]; ring
    rw [hn]
    apply congrArg (sumWords n)
    funext y
    simp [bits,Real.negMulLog,div_eq_mul_inv]; ring
  unfold rowScore crossEntropy
  rw [he]
  simp only [sub_eq_add_neg, expect_add, expect_neg]
  ring

theorem abs_cross_append {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (hdr : d+r=1)
    (Q : Word → ℝ) (hQ : ∀ y, 0 < Q y) (K : ℝ) (hK : 0 < K)
    (hprod : ∀ y z, Q y * Q z / K ≤ Q (y++z) ∧ Q (y++z) ≤ K * Q y * Q z)
    (x z : Word) :
    |crossEntropy d r Q (x++z) - (crossEntropy d r Q x + crossEntropy d r Q z)| ≤ bits K := by
  have lt0 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have short (u v : Word) :
      -bits (Q u) - bits (Q v) - bits K ≤ -bits (Q (u++v)) ∧
      -bits (Q (u++v)) ≤ -bits (Q u) - bits (Q v) + bits K := by
    obtain ⟨hl,hu⟩ := hprod u v
    have low := Real.log_le_log (div_pos (mul_pos (hQ _) (hQ _)) hK) hl
    have high := Real.log_le_log (hQ _) hu
    rw [Real.log_div (mul_pos (hQ _) (hQ _)).ne' hK.ne', Real.log_mul (hQ _).ne' (hQ _).ne'] at low
    rw [Real.log_mul (mul_pos hK (hQ _)).ne' (hQ _).ne', Real.log_mul hK.ne' (hQ _).ne'] at high
    unfold bits
    constructor <;> (field_simp; linarith)
  have iterate (c : ℝ) :
      expect d r x (fun u => expect d r z (fun v => -bits (Q u) - bits (Q v) + c)) =
        crossEntropy d r Q x + crossEntropy d r Q z + c := by
    simp only [sub_eq_add_neg, expect_add, expect_const _ _ hdr, crossEntropy]
  unfold crossEntropy
  rw [expect_append, abs_le]
  have low := expect_mono d r hd hr x _ _ (fun u =>
    expect_mono d r hd hr z _ _ (fun v => show -bits (Q u) - bits (Q v) + (-bits K) ≤ -bits (Q (u++v))
      by simpa [sub_eq_add_neg] using (short u v).1))
  have hi := expect_mono d r hd hr x _ _ (fun u => expect_mono d r hd hr z _ _ (fun v => (short u v).2))
  rw [iterate] at low hi
  unfold crossEntropy at low hi
  constructor <;> linarith

/-- TIT VI.A/C. For ordinary deletion rows the only unbounded correction when
cutting a score is the old cut entropy. Each quasi-product cross-entropy
boundary charge is at most log₂ K. -/
theorem rowScore_split_drift {n m : Nat} {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hdr : d+r=1) (Q : Word → ℝ) (hQ : ∀ y, 0 < Q y) (K : ℝ) (hK : 0 < K)
    (hprod : ∀ y z, Q y * Q z / K ≤ Q (y++z) ∧ Q (y++z) ≤ K * Q y * Q z)
    (x : Raw n) (z : Raw m) :
    |rowScore d r Q (List.ofFn (Fin.append x z)) -
      (rowScore d r Q (List.ofFn x) + rowScore d r Q (List.ofFn z)) -
      conditionalCutEntropy (seamTable d r x z) (n+1)| ≤ bits K := by
  have hs := row_entropy_split d r hdr x z
  have hc := abs_cross_append hd hr hdr Q hQ K hK hprod (List.ofFn x) (List.ofFn z)
  rw [rowScore_as_entropy d r Q (Fin.append x z), rowScore_as_entropy d r Q x, rowScore_as_entropy d r Q z, List.ofFn_fin_append]
  convert hc using 2; linarith

end BDC.RowSplit
