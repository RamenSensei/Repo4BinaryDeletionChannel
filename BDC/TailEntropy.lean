import BDC.Localization

/-! TIT (6). A finite experiment whose integer-valued cut estimator has a
uniform exponential tail has uniformly bounded conditional cut entropy. -/
namespace BDC.TailEntropy
open BDC.Localization Finset
open scoped BigOperators
noncomputable section

theorem tail_entropy {Ω O : Type*} [Fintype Ω] [Fintype O]
    (w : Ω → ℝ) (hw : ∀ z, 0≤w z) (h1 : ∑ z,w z=1)
    (obs : Ω → O) (cut : Ω → ℕ) (t : ℕ) (hc : ∀ z, cut z<t+1) (est : O → ℕ)
    {B b : ℝ} (hB : 0<B) (hb : 0<b)
    (tail : ∀ u : ℝ, 0≤u → mass w (fun z => u < (errorSize (est (obs z)) (cut z):ℝ)) ≤
      B*Real.exp (-b*u)) :
    conditionalCutEntropy (cutJoint w obs cut) (t+1) ≤ Real.log 3/Real.log 2+B/(1-Real.exp (-b)) := by
  classical
  let E (z : Ω) := errorSize (est (obs z)) (cut z)
  let N := univ.sup E
  let q := Real.exp (-b)
  have qn : 0≤q := (Real.exp_pos _).le
  have q1 : q<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have layer (z : Ω) : (E z:ℝ) = ∑ n ∈ range N, if n<E z then (1:ℝ) else 0 := by
    have le : E z≤N := le_sup (mem_univ z)
    have filter : (range N).filter (·<E z)=range (E z) := by
      ext k;simp only [mem_filter,mem_range];omega
    rw [←sum_filter,filter];simp
  have mean : ∑ z,w z*(E z:ℝ) ≤ B/(1-q) := by
    calc
      _ = ∑ n ∈ range N, mass w (fun z => n<E z) := by
        conv_lhs => arg 2;ext z;rw [layer z,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro n _
        unfold mass
        apply sum_congr rfl
        intro z _
        by_cases h : n<E z <;> simp [h]
      _ ≤ ∑ n ∈ range N, B*q^n := by
        apply sum_le_sum;intro n _
        have e := tail n (Nat.cast_nonneg n)
        rw [mul_comm (-b),Real.exp_nat_mul] at e
        simpa only [E,q,Nat.cast_lt] using e
      _ ≤ _ := by
        rw [←mul_sum,geom_sum_eq q1.ne]
        have ep := pow_nonneg qn N
        have eq : (q^N-1)/(q-1) = (1-q^N)/(1-q) := by
          rw [←neg_div_neg_eq];congr 1 <;> ring
        rw [eq,←mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr q1.le)
        nlinarith [mul_nonneg hB.le ep]
  let J := cutJoint w obs cut
  have pos (o i) : 0≤J o i := by
    apply sum_nonneg;intro z _;split <;> first | exact hw z | rfl
  have norm : ∑ o,∑ i ∈ range (t+1),J o i=1 := by
    simpa [J,h1] using sum_joint w obs cut (t+1) hc (fun _ _ => 1)
  have bound := conditional_entropy_of_mean J (t+1) est pos norm
  have dot := sum_joint w obs cut (t+1) hc (fun o i => (errorSize i (est o):ℝ))
  have symm (z) : errorSize (cut z) (est (obs z)) = E z := by dsimp [E,errorSize];omega
  rw [show (∑ o, ∑ i ∈ range (t+1), J o i*(errorSize i (est o):ℝ)) = _ from dot] at bound
  simp only [symm] at bound
  exact bound.trans (add_le_add (le_refl _) mean)

end
end BDC.TailEntropy
