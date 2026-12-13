import BDC.PoissonEntropyLimit
import BDC.RunWitnessData

/-! From the rational interval certificate to the explicit six-parameter
Poisson witness. Entropy interval evaluations use nats, then are converted
to the same bits as the finite deletion channel. -/
namespace BDC.RunWitnessReal
open BDC.RunWitnessData BDC.PoissonEntropyLimit BDC.EntropyIntervals Finset
open scoped BigOperators
noncomputable section

def w (i : Fin 6) : ℝ := weight i
def lam (i : Fin 6) : ℝ := slope i * Real.log 2
private def p (i : Fin 6) := pois (lam i)
private def z := mix w p
private def t := positivePart z

theorem weight_nn (i : Fin 6) : 0≤w i := by unfold w;exact_mod_cast weight_nonnegative i
private theorem lpos : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
theorem weight_total_real : ∑ i,w i=1 := by unfold w; exact_mod_cast weight_total
theorem lam_pos (i : Fin 6) : 0<lam i := mul_pos (Nat.cast_pos.mpr (slope_pos i)) lpos
theorem mean_pos : 0<∑ i,w i*lam i := by
  apply Finset.sum_pos
  · intro i _
    have pw : 0<weight i := by fin_cases i <;> decide +kernel
    exact mul_pos (by unfold w;exact_mod_cast pw) (lam_pos i)
  · exact Finset.univ_nonempty
private theorem l2pos : (0:ℚ)<l2 := by norm_num [l2]

private theorem trunc_le (a : ℚ) : down a≤a := by
  have g : (0:ℚ)<grid := by norm_num [grid]
  exact (div_le_iff₀ g).mpr (Int.floor_le _)
private theorem le_trunc (a : ℚ) : a≤up a := by
  have g : (0:ℚ)<grid := by norm_num [grid]
  exact (le_div_iff₀ g).mpr (Int.le_ceil _)
private theorem dn_nn {a : ℚ} (h : 0≤a) : 0≤down a := by
  have g : (0:ℚ)<grid := by norm_num [grid]
  apply div_nonneg _ g.le
  exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg h g.le)

private theorem real_qsum (n : ℕ) (f : ℕ→ℚ) : (qsum n f:ℝ)=∑ j ∈ range n, (f j:ℝ) := by
  rw [qsum_eq];push_cast;rfl
private theorem real_six (f : Fin 6→ℚ) : (six f:ℝ)=∑ i,(f i:ℝ) := by rw [six_eq];push_cast;rfl

private theorem model (i : Fin 6) (k : ℕ) :
  p i k=(zeroMass i:ℝ)*((slope i:ℝ)*Real.log 2)^k/k.factorial := by
  unfold p pois lam zeroMass
  push_cast
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]

private theorem mass_bounds (i : Fin 6) (k : ℕ) : 0≤poissonLo i k ∧ (poissonLo i k:ℝ)≤p i k ∧ p i k≤(poissonHi i k:ℝ) := by
  have z0 : 0≤zeroMass i := by unfold zeroMass;positivity
  have sl : (0:ℝ)≤slope i := Nat.cast_nonneg _
  have fac : (0:ℝ)≤k.factorial := Nat.cast_nonneg _
  have a : (0:ℝ)≤l2 := by exact_mod_cast l2pos.le
  have zm : 0≤(zeroMass i:ℝ) := by exact_mod_cast z0
  let base (x : ℝ) := (zeroMass i:ℝ)*((slope i:ℝ)*x)^k/k.factorial
  have mono {x y : ℝ} (xn : 0≤x) (xy : x≤y) : base x≤base y :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg sl xn) (mul_le_mul_of_nonneg_left xy sl) k) zm) fac
  refine ⟨dn_nn (div_nonneg (mul_nonneg z0 (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) l2pos.le) _)) (Nat.cast_nonneg _)),?_,?_⟩
  · apply le_trans _ (show base l2≤p i k from (mono a ln_two.1).trans_eq (model i k).symm)
    unfold base poissonLo
    exact_mod_cast trunc_le (zeroMass i*(slope i*l2)^k/k.factorial)
  · apply le_trans (show p i k≤base u2 from (model i k).trans_le (mono lpos.le ln_two.2))
    unfold base poissonHi
    exact_mod_cast le_trunc (zeroMass i*(slope i*u2)^k/k.factorial)

private theorem zero_eq : z 0=(empty:ℝ) := by
  unfold z mix empty
  rw [real_six];apply sum_congr rfl;intro i _
  rw [model];simp [w]

private theorem pos_bounds (k : ℕ) : 0≤psLo k ∧ (psLo k:ℝ)≤t k ∧ t k≤(psHi k:ℝ) := by
  have den : (0:ℝ)<1-(empty:ℝ) := sub_pos.mpr (by exact_mod_cast empty_bounds.2)
  have lo : (six (fun i => weight i * poissonLo i k):ℝ)≤z k := by
    rw [real_six];unfold z mix;apply sum_le_sum;intro i _
    push_cast;exact mul_le_mul_of_nonneg_left (mass_bounds i k).2.1 (weight_nn i)
  have hi : z k≤(six (fun i => weight i * poissonHi i k):ℝ) := by
    rw [real_six];unfold z mix;apply sum_le_sum;intro i _
    push_cast;exact mul_le_mul_of_nonneg_left (mass_bounds i k).2.2 (weight_nn i)
  by_cases zero : k=0
  · simp [t,positivePart,psLo,psHi,zero]
  · rw [psLo,psHi,t,positivePart,if_neg zero,if_neg zero,if_neg zero,zero_eq]
    refine ⟨dn_nn (div_nonneg (by rw [six_eq];exact sum_nonneg (fun i _ => mul_nonneg (weight_nonnegative i) (mass_bounds i k).1)) (sub_nonneg.mpr empty_bounds.2.le)),?_,?_⟩
    · apply le_trans _ (div_le_div_of_nonneg_right lo den.le)
      exact_mod_cast trunc_le (six (fun i => weight i*poissonLo i k)/(1-empty))
    · apply le_trans (div_le_div_of_nonneg_right hi den.le)
      exact_mod_cast le_trunc (six (fun i => weight i*poissonHi i k)/(1-empty))

private theorem pair_bounds (k : ℕ) : 0≤sumLo k ∧ (sumLo k:ℝ)≤convolution t k ∧ convolution t k≤(sumHi k:ℝ) := by
  have lo (k) : (0:ℝ)≤(psLo k:ℝ) := by exact_mod_cast (pos_bounds k).1
  have pos (k) := (lo k).trans (pos_bounds k).2.1
  rw [sumLo,sumHi,qsum_eq,convolution,real_qsum];push_cast
  refine ⟨sum_nonneg (fun j _ => mul_nonneg (pos_bounds j).1 (pos_bounds _).1),sum_le_sum (fun j _ => ?_),sum_le_sum (fun j _ => ?_)⟩
  · exact mul_le_mul (pos_bounds _).2.1 (pos_bounds _).2.1 (lo _) (pos _)
  · exact mul_le_mul (pos_bounds _).2.2 (pos_bounds _).2.2 (pos _) ((pos _).trans (pos_bounds _).2.2)

/-- All premises are finite rational inequalities on the listed grid, including
the final comparison to 1/9. They can be certified without real computations. -/
structure Arithmetic : Prop where
  bounds (k : ℕ) (hk : k<cutoff) : psHi k≤1 ∧ sumHi k≤1 ∧ ∀ i,poissonHi i k≤1
  tail (i : Fin 6) : 0≤slope i*u2+1-qsum cutoff (fun k => (k+1:ℚ)*poissonLo i k)
  margin : meanSlope*u2^2/9 ≤ start*((1-join)*single+join*double)-averageUpper

private theorem rounded {l u : ℚ} {x : ℝ} (nn : 0≤l) (lo : (l:ℝ)≤x) (hi : x≤(u:ℝ)) (u1 : u≤1) :
    (hLower l u:ℝ)≤Real.negMulLog x ∧ Real.negMulLog x≤(hUpper l u:ℝ) := by
  have e := enclose l u ((by exact_mod_cast nn : (0:ℝ)≤l).trans lo) (hi.trans (by exact_mod_cast u1)) lo hi
  exact ⟨(by exact_mod_cast trunc_le (low l u) : (hLower l u:ℝ)≤(low l u:ℝ)).trans e.1,
    e.2.trans (by exact_mod_cast le_trunc (high l u) : (high l u:ℝ)≤(hUpper l u:ℝ))⟩

private theorem entropy_lowers (a : Arithmetic) : (single:ℝ)≤entropyPrefix cutoff t*Real.log 2 ∧
    (double:ℝ)≤entropyPrefix cutoff (convolution t)*Real.log 2 := by
  unfold single double entropyPrefix
  rw [real_qsum,real_qsum,div_mul_cancel₀ _ lpos.ne',div_mul_cancel₀ _ lpos.ne']
  constructor <;> apply sum_le_sum <;> intro k hk
  · exact (rounded (pos_bounds k).1 (pos_bounds k).2.1 (pos_bounds k).2.2 (a.bounds k (mem_range.mp hk)).1).1
  · exact (rounded (pair_bounds k).1 (pair_bounds k).2.1 (pair_bounds k).2.2 (a.bounds k (mem_range.mp hk)).2.1).1

private theorem entropy_upper (a : Arithmetic) (i : Fin 6) : upper cutoff (lam i) (p i)*Real.log 2 ≤ (upperNat i:ℝ) := by
  unfold upper upperNat
  rw [div_mul_cancel₀ _ lpos.ne'];push_cast
  rw [real_qsum,real_qsum];push_cast
  have part := sum_le_sum (s:=range cutoff) (fun k hk =>
    (rounded (mass_bounds i k).1 (mass_bounds i k).2.1 (mass_bounds i k).2.2 ((a.bounds k (mem_range.mp hk)).2.2 i)).2)
  have tmom := sum_le_sum (s:=range cutoff) (fun k _ => mul_le_mul_of_nonneg_left (mass_bounds i k).2.1 (by positivity : 0≤(k:ℝ)+1))
  have sl := mul_le_mul_of_nonneg_left ln_two.2 (Nat.cast_nonneg (slope i) : 0≤(slope i:ℝ))
  have tail : 0≤(slope i:ℝ)*(u2:ℝ)+1-∑ k ∈ range cutoff,((k:ℝ)+1)*(poissonLo i k:ℝ) := by
    have H : (0:ℝ)≤((slope i*u2+1-qsum cutoff (fun k => (k+1:ℚ)*poissonLo i k):ℚ):ℝ) := by exact_mod_cast a.tail i
    push_cast at H;rw [real_qsum] at H;push_cast at H;exact H
  have mul := (mul_le_mul_of_nonneg_left (show lam i+1-(∑ k ∈ range cutoff,((k:ℝ)+1)*p i k) ≤ (slope i:ℝ)*(u2:ℝ)+1-(∑ k ∈ range cutoff,((k:ℝ)+1)*(poissonLo i k:ℝ)) by unfold lam;linarith only [tmom,sl]) lpos.le).trans
    (mul_le_mul_of_nonneg_right ln_two.2 tail)
  linarith

/-- The arithmetic witness is strong enough for the actual finite truncation
of the lower bound on binary deletion capacity. -/
theorem certified (a : Arithmetic) : (∑ i,w i*lam i)/9 ≤ witness cutoff w lam := by
  have h := entropy_lowers a
  have upperSum : (∑ i,w i*upper cutoff (lam i) (p i))*Real.log 2 ≤ (averageUpper:ℝ) := by
    rw [sum_mul,averageUpper,real_six];apply sum_le_sum;intro i _
    push_cast;rw [mul_assoc];exact mul_le_mul_of_nonneg_left (entropy_upper a i) (weight_nn i)
  have slopeEq : ∑ i,w i*lam i=(meanSlope:ℝ)*Real.log 2 := by
    rw [meanSlope,real_six,sum_mul];apply sum_congr rfl;intro i _;simp [lam,w,mul_assoc]
  have sn : 0≤(meanSlope:ℝ) := by
    rw [meanSlope,real_six];apply sum_nonneg;intro i _;push_cast;exact mul_nonneg (weight_nn i) (Nat.cast_nonneg _)
  have bound : (meanSlope:ℝ)*(u2:ℝ)^2/9 ≤ (start:ℝ)*((1-(join:ℝ))*(single:ℝ)+(join:ℝ)*(double:ℝ))-(averageUpper:ℝ) := by exact_mod_cast a.margin
  have realL := (mul_self_le_mul_self lpos.le ln_two.2)
  have squared : (Real.log 2)^2 ≤ (u2:ℝ)^2 := by simpa only [pow_two] using realL
  have low := mul_le_mul_of_nonneg_left squared sn
  have j0 : 0≤(join:ℝ) := by exact_mod_cast join_bounds.1
  have j1 : 0≤1-(join:ℝ) := sub_nonneg.mpr (by exact_mod_cast join_bounds.2)
  have diff := add_le_add (mul_le_mul_of_nonneg_left h.1 j1) (mul_le_mul_of_nonneg_left h.2 j0)
  have run := mul_le_mul_of_nonneg_left diff (by exact_mod_cast start_nonneg : 0≤(start:ℝ))
  change _ ≤ burn (z 0) (entropyPrefix cutoff t) (entropyPrefix cutoff (convolution t)) - _
  rw [slopeEq]
  apply le_of_mul_le_mul_right _ lpos
  rw [sub_mul,zero_eq,burn]
  have es : (start:ℝ)=(1-(empty:ℝ))^2*(1+(empty:ℝ)^2) := by simp [start]
  have ej : (join:ℝ)=(empty:ℝ)*(1-(empty:ℝ))*(1+(empty:ℝ)^2) := by simp [join]
  rw [←es,←ej]
  change _ ≤ _ - (∑ i,w i*upper cutoff (lam i) (p i))*Real.log 2
  nlinarith only [low,bound,run,upperSum]

end
end BDC.RunWitnessReal
