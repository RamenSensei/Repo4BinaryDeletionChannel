import BDC.RunMaskScore

/-! Once the zero positions are fixed, erasing them leaves an iid positive
length at each surviving color. The hidden labels are used only for the
conditional lower bound, while the entropy on the right is unmarked. -/
namespace BDC.RunConditionalWord
open BDC.AlternatingEntropy BDC.AlternatingRuns BDC.RunObservationEntropy BDC.PositiveRunGroups
open BDC.RunMaskScore Finset
open scoped Classical
noncomputable section

private def attachCounts {n B : ℕ} (m : Fin n→Bool) (x : Fin n→Fin B) : Counts n B :=
  fun i => if m i then (x i).succ else 0

private def rawE {B n : ℕ} (p : Fin B→ℝ) (b : Bool) (m : Fin n→Bool) (f : List Bool→ℝ) :=
  ∑ x, iid p n x * f (word b (attachCounts m x))

private def activeE {B : ℕ} (p : Fin B→ℝ) (c : List Bool) (f : List Bool→ℝ) :=
  ∑ x, iid p c.length x * f (out c x)

private theorem raw_step {B n : ℕ} (p : Fin B→ℝ) (b : Bool) (m : Fin (n+1)→Bool) (f : List Bool→ℝ) :
    rawE p b m f = ∑ s,p s*rawE p (!b) (Fin.tail m) (fun w => f ((if m 0 then List.replicate (s.val+1) b else [])++w)) := by
  unfold rawE
  rw [BDC.PositiveRunGroups.sum_cons]
  apply sum_congr rfl;intro s _;congr 1;apply sum_congr rfl;intro x _;congr 1
  have t : Fin.tail (attachCounts m (Fin.cons s x))=attachCounts (Fin.tail m) x := by
    funext j;cases h : m j.succ <;> simp [Fin.tail,attachCounts,h]
  rw [word,t]
  cases h : m 0 <;> simp [attachCounts,h]

private theorem active_step {B : ℕ} (p : Fin B→ℝ) (b : Bool) (c : List Bool) (f : List Bool→ℝ) :
    activeE p (b::c) f = ∑ s,p s*activeE p c (fun w=>f (List.replicate (s.val+1) b++w)) := by
  unfold activeE
  apply (BDC.PositiveRunGroups.sum_cons p c.length (fun x=>f (out (b::c) x))).trans
  apply sum_congr rfl;intro s _;congr 1;apply sum_congr rfl;intro x _;congr 1
  simp [out,emit,List.ofFn_succ]

private theorem masked_exp {B n : ℕ} (p : Fin B→ℝ) (pt : ∑ i,p i=1) (b : Bool)
    (m : Fin n→Bool) (f : List Bool→ℝ) : rawE p b m f=activeE p (colors b (List.ofFn m)) f := by
  induction n generalizing b f with
  | zero =>
    change (∑ x : Fin 0→Fin B,iid p 0 x*f [])=∑ x : Fin 0→Fin B,iid p 0 x*f []
    rfl
  | succ n ih =>
    have ls : List.ofFn m = m 0 :: List.ofFn (Fin.tail m) := List.ofFn_succ
    cases keep : m 0 with
    | false => rw [raw_step,ls,keep];simp [colors,←sum_mul,pt,ih]
    | true => rw [raw_step,ls,keep];simp [colors,active_step,ih]

theorem fixed {B n : ℕ} (p : Fin B→ℝ) (pt : ∑ i,p i=1) (m : Fin n→Bool) :
    obsH (iid p n) (fun x => encoded (fun i => if m i then (x i).succ else 0)) = E p (colors false (List.ofFn m)) := by
  have eq := of_expectations (iid p n) (iid p (colors false (List.ofFn m)).length)
    (fun x => observed (attachCounts m x)) (out (colors false (List.ofFn m))) (masked_exp p pt false m)
  change obsH _ (fun x => encoded (attachCounts m x)) = _
  apply Eq.trans _ eq
  apply same
  intro x y
  constructor
  · intro h
    exact (decode (attachCounts m x)).symm.trans ((congrArg (BDC.Subadditivity.word (n*B)) h).trans (decode (attachCounts m y)))
  · intro h
    exact congrArg (BDC.Subadditivity.encode (n*B)) h

theorem lower {B n : ℕ} (z : Fin (B+1)→ℝ) (zn : ∀ i,0≤z i) (zt : ∑ i,z i=1) (q : z 0 < 1)
    (m : Fin n→Bool) : score (H1 z) (H2 z) (colors false (List.ofFn m)) ≤
     obsH (iid (positiveLaw z) n) (fun x => encoded (fun i => if m i then (x i).succ else 0)) := by
  rw [fixed _ (positiveLaw_total z zt q)]
  exact BDC.PositiveRunGroups.lower z zn zt q _

end
end BDC.RunConditionalWord
