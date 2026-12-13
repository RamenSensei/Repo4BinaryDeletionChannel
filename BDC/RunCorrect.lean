import BDC.RunCode

namespace BDC.RunCode
open BDC.Channel BDC.Information BDC.AntiConcentration BDC.Subadditivity BDC.Decoding Finset
open scoped Classical
noncomputable section

private theorem count_const {d r : ℝ} (dr : d+r=1) (n : ℕ) (s : ℝ) :
    countExpect d r n (fun _=>s)=s := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [countExpect,ih,←add_mul,dr,one_mul]

private theorem count_sub (d r : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    countExpect d r n (fun k=>f k-g k) = countExpect d r n f - countExpect d r n g := by
  simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using countExpect_linear d r 1 (-1) n f g

theorem row_succeeds {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (dr : d+r=1)
    (t : ℕ) (ht : 0<t) (large : 300 ≤ t*r) (x : Msg t) :
    7/8 ≤ expect d r (send t x) (fun y=> if decode r t ht y=x then 1 else 0) := by
  let G := fun y => if decode r t ht y=x then (1:ℝ) else 0
  let bad := fun i k => if closeTo r t i k then (0:ℝ) else 1
  let W := fun k l s => List.replicate k false ++ List.replicate l true ++ List.replicate s false
  have point (k l s) : 1 - bad x.1 k - bad x.2 l ≤ G (W k l s) := by
    by_cases h : closeTo r t x.1 k <;> by_cases h' : closeTo r t x.2 l
    · have eq : decode r t ht (W k l s) = x := dec_correct hr ht h h'
      simp only [G,eq,bad,h,h',if_true,sub_zero,le_refl]
    all_goals dsimp [bad,G];split_ifs <;> norm_num at *
  have fit (k l) : 1 - bad x.1 k - bad x.2 l ≤
      countExpect d r (pad t x) (fun s=>G (W k l s)) := by
    apply (count_const dr _ _).symm.le.trans
    exact count_mono _ _ hd hr.le _ _ _ (point k l)
  have joined : expect d r (send t x) G = countExpect d r (len t x.1) (fun k=>
      countExpect d r (len t x.2) (fun l=>countExpect d r (pad t x) (fun s=>G (W k l s)))) := by
    simp only [send,expect_append,counts_replicate,W]
  change 7/8 ≤ expect d r (send t x) G
  rw [joined]
  have mid (k) : countExpect d r (len t x.2) (fun l => 1-bad x.1 k-bad x.2 l) =
      1-bad x.1 k-countExpect d r (len t x.2) (bad x.2) := by rw [count_sub,count_const dr]
  have low : 7/8 ≤ countExpect d r (len t x.1) (fun k=>countExpect d r (len t x.2) (fun l=>1-bad x.1 k-bad x.2 l)) := by
    simp only [mid,count_sub,count_const dr]
    have h₁ : countExpect d r (len t x.1) (bad x.1) ≤ 1/16 := one_run hd hr dr t large x.1
    have h₂ : countExpect d r (len t x.2) (bad x.2) ≤ 1/16 := one_run hd hr dr t large x.2
    linarith
  exact low.trans (count_mono d r hd hr.le _ _ _ (fun k=>count_mono d r hd hr.le _ _ _ (fit k)))

set_option maxHeartbeats 1000000 in
theorem finite_gain {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (dr : d+r=1)
    (t : ℕ) (ht : 0<t) (large : 300 ≤ t*r) :
    (7/4)*Real.log t - Real.log 2 ≤ BDC.Rate.blockCapacity d (block t)*Real.log 2 := by
  letI : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  have ed : 1-d=r := by linarith
  have corr (x : Msg t) : (7/8:ℝ) ≤ expect d (1-d) (List.ofFn (rawCode t x))
      (fun y=>if decode r t ht y=x then 1 else 0) := by
    rw [raw_word,ed]; exact row_succeeds hd hr dr t ht large x
  have b := word_decoder (X:=Msg t) (n:=block t) d hd (by linarith) (rawCode t) (decode r t ht) (7/8) (fun x => (corr x).trans_eq (by
    apply congrArg (expect d (1-d) (List.ofFn (rawCode t x)));funext y;split_ifs <;> rfl))
  have num : Real.log (Fintype.card (Msg t)) = 2*Real.log t := by
    simp only [Msg,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    rw [Real.log_mul (by positivity) (by positivity)];ring
  rw [num] at b
  linarith


end
end BDC.RunCode
