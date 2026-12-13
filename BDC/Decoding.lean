import BDC.BlockLower

namespace BDC.Decoding
open BDC.Subadditivity BDC.Information BDC.Channel BDC.EntropyMaps BDC.Rate Finset
open scoped Classical
noncomputable section

/-- The expected log likelihood ratio dominates the score of any normalized or
subnormalized tilted reference on the same finite experiment. -/
theorem gibbs_sub {X : Type*} [Fintype X] (q v : X → ℝ)
    (hq : ∀ x, 0 ≤ q x) (hv : ∀ x, 0 ≤ v x) (tot : ∑ x, q x=1) (sub : ∑ x,v x ≤ 1)
    (abscont : ∀ x, 0<q x → 0<v x) : 0 ≤ divNat q v := by
  have b := log_sum q v hq hv abscont
  rw [tot] at b
  apply le_trans _ b
  simp only [term,Real.log_one,zero_sub,one_mul,neg_nonneg]
  exact Real.log_nonpos (sum_nonneg (fun x _ => hv x)) sub

def uniform (X : Type*) [Fintype X] (_ : X) : ℝ := (Fintype.card X : ℝ)⁻¹

theorem uniform_total (X : Type*) [Fintype X] [Nonempty X] : ∑ x : X, uniform X x = 1 := by
  have pos : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  simp [uniform,pos.ne']

/-- A finite decoder with correct probability s on equiprobable messages gives
at least s log(N) - log 2 nats on the underlying channel. -/
theorem decoder_info {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (K : X → Y → ℝ) (nn : ∀ x y,0≤K x y) (tot : ∀ x,∑ y,K x y=1) (dec : Y → X) :
    (∑ x : X, uniform X x*∑ y, if dec y=x then K x y else 0)*Real.log (Fintype.card X) - Real.log 2 ≤
      info (uniform X) K := by
  let N := (Fintype.card X:ℝ)
  have N0 : 0<N := by dsimp [N];exact_mod_cast Fintype.card_pos
  let p := uniform X
  let M := mix p K
  let U := fun z : X × Y => p z.1*K z.1 z.2
  let V := fun z : X × Y => (M z.2 / 2)*(if dec z.2=z.1 then 1 else N⁻¹)
  have pp (x:X) : 0 < p x := inv_pos.mpr N0
  have u0 (z) : 0 ≤ U z := mul_nonneg (pp _).le (nn ..)
  have m0 (y) : 0 ≤ M y := sum_nonneg (fun x _ => mul_nonneg (pp _).le (nn x y))
  have mt : ∑ y,M y = 1 := by
    dsimp [M,mix]; rw [sum_comm]
    simp only [← mul_sum,tot,mul_one,p,uniform_total]
  have ut : ∑ z,U z=1 := by simp only [U,Fintype.sum_prod_type,←mul_sum,tot,mul_one,p,uniform_total]
  have v0 (z) : 0 ≤ V z := by dsimp [V];split <;> positivity [m0 z.2]
  have vt : ∑ z,V z ≤ 1 := by
    rw [Fintype.sum_prod_type,sum_comm]
    calc
      _ ≤ ∑ y,∑ x : X, ((M y/2)*(if dec y=x then 1 else 0) + (M y/2)*N⁻¹) := by
        apply sum_le_sum;intro y _;apply sum_le_sum;intro x _
        by_cases e : dec y=x <;> simp [e,V] <;> positivity [m0 y]
      _ = 1 := by
        have r (y) : (∑ x : X, (M y/2)*(if dec y=x then 1 else 0))=M y/2 := by simp [←mul_sum]
        have r' (y) : (∑ _ : X, (M y/2)*N⁻¹)=M y/2 := by
          simp only [sum_const,card_univ,nsmul_eq_mul];change N*(_*N⁻¹)=_;field_simp
        simpa only [sum_add_distrib,r,r',←sum_div,mt] using (show (1:ℝ)/2+1/2=1 by norm_num)
  have pos (x y) (h : 0<K x y) : 0<M y :=
    (mul_pos (pp x) h).trans_le (single_le_sum (f:=fun i=>p i*K i y) (fun i _=>mul_nonneg (pp _).le (nn ..)) (mem_univ x))
  have ac (z) (h : 0 < U z) : 0 < V z := by
    have mpos := pos z.1 z.2 (pos_of_mul_pos_right h (pp _).le)
    dsimp [V];split <;> positivity
  have kl := gibbs_sub U V u0 v0 ut vt ac
  have atom (x y) : term (U (x,y)) (V (x,y)) =
      p x*term (K x y) (M y) + U (x,y)*Real.log 2 -
      (if dec y=x then U (x,y) else 0)*Real.log N := by
    rcases (nn x y).eq_or_lt with hz|hp
    · simp [term,U,←hz]
    · have hM := pos x y hp
      dsimp [U,V,term]
      by_cases e : dec y=x <;>
        simp only [e,if_true,if_false,mul_one,zero_mul,sub_zero,
          Real.log_mul (pp x).ne' hp.ne',Real.log_mul (div_pos hM (by norm_num : (0:ℝ)<2)).ne' (inv_pos.mpr N0).ne',
          Real.log_div hM.ne' (by norm_num : (2:ℝ)≠0),Real.log_inv,
          show Real.log (p x) = -Real.log N from Real.log_inv _] <;> ring
  have good (x) : (∑ y, if dec y=x then U (x,y) else 0) =
      p x*∑ y,if dec y=x then K x y else 0 := by simp [U,mul_sum,mul_ite]
  have ut' : ∑ x,∑ y,U (x,y) = 1 := Fintype.sum_prod_type U |>.symm.trans ut
  unfold divNat at kl
  rw [Fintype.sum_prod_type] at kl
  simp only [atom,sum_sub_distrib,sum_add_distrib,←sum_mul,good,←mul_sum,ut',one_mul] at kl
  change _ ≤ ∑ x,p x*∑ y,term (K x y) (M y)
  dsimp only [p,N] at *;linarith

/-- Embed a codebook in the actual finite raw alphabet, preserving mixture and information. -/
theorem code_lower {X : Type} [Fintype X] [Nonempty X] {n : ℕ} (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (code : X → Raw n) (dec : Out n → X) :
    (∑ x : X, uniform X x*∑ y, if dec y=x then Krow d (1-d) (code x) y else 0)*Real.log (Fintype.card X) -
      Real.log 2 ≤ blockCapacity d n * Real.log 2 := by
  let p := uniform X
  let q := push code p
  let K := @Krow d (1-d) n
  let π : InputLaw n := ⟨q,fun a => sum_nonneg (fun x _ => by split <;> first | exact inv_nonneg.mpr (Nat.cast_nonneg _) | rfl),
    (sum_push code p).trans (uniform_total X)⟩
  have mixed : mix p (fun x => K (code x)) = mix q K := by
    funext y; exact (weighted p code (fun z=>K z y)).symm
  have e : info p (fun x => K (code x)) = info q K := by
    unfold info; rw [mixed];exact (weighted p code (fun a=>divNat (K a) (mix q K))).symm
  have b := decoder_info (fun x=>K (code x)) (fun x y => row_nonneg _ _ hd (sub_nonneg.mpr hd1) _ _)
    (fun x => Krow_total (by ring) (code x)) dec
  change _ ≤ info p (fun x=>K (code x)) at b
  rw [e,info_row] at b
  exact b.trans (mul_le_mul_of_nonneg_right (le_blockCapacity d n π) (Real.log_nonneg (by norm_num)))

theorem word_decoder {X : Type} [Fintype X] [Nonempty X] {n : ℕ} (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (code : X → Raw n) (dec : Word → X) (s : ℝ)
    (good : ∀ x,s ≤ Channel.expect d (1-d) (List.ofFn (code x)) (fun y=> if dec y=x then 1 else 0)) :
    s*Real.log (Fintype.card X)-Real.log 2 ≤ blockCapacity d n*Real.log 2 := by
  let D := fun y : Out n => dec (word n y)
  let score := fun x : X => ∑ y : Out n, if D y=x then Krow d (1-d) (code x) y else 0
  have enough (x) : s ≤ score x := by
    let j := fun y : Word => if dec y=x then (1:ℝ) else 0
    have e : score x = ∑ y : Out n, row d (1-d) (List.ofFn (code x)) (word n y)*j (word n y) := by
      apply sum_congr rfl;intro y _
      change (if D y=x then _ else 0) = _*(if D y=x then 1 else 0)
      split_ifs <;> simp [Krow]
    rw [e,sum_out n (fun y=>row d (1-d) (List.ofFn (code x)) y*j y)]
    have a := sum_row_mul d (1-d) (List.ofFn (code x)) j
    rw [List.length_ofFn] at a
    exact (good x).trans_eq a.symm
  have avg : s ≤ ∑ x, uniform X x*score x := by
    calc
      _ = ∑ x : X, uniform X x*s := by rw [←sum_mul,uniform_total,one_mul]
      _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (enough x) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have b := code_lower (X:=X) (n:=n) d hd hd1 code D
  have lg : 0 ≤ Real.log (Fintype.card X) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α:=X))
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_right avg lg) _).trans b

end
end BDC.Decoding
