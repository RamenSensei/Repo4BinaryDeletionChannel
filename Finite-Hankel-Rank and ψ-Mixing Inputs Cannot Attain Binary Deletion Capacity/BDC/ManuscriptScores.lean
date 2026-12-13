import BDC.CyclicGenuine
import BDC.CyclicVariation

/-! Section VI.A at every raw word length. All the cut bounds below are obtained
from the source and its positive information rate. -/
namespace BDC.ManuscriptScores
open BDC.Channel BDC.Information BDC.Thinning BDC.Rate BDC.CyclicMean BDC.MeanScore
open BDC.Cylinders (Stationary Family mass)
open scoped Topology
open Filter
noncomputable section

/-- TIT (8) simultaneously for the stationary mixture and every raw phase,
including lengths which end inside an aligned block. -/
theorem all_lengths {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : BDC.CyclicGeometry.System P)
    (hp : Stationary P) (positive : 0<rate d P) :
    ∃ B : ℝ, 0≤B ∧ ∀ n : ℕ,
      |mean d P (retained d P) n - n*rate d P| ≤ B ∧
      ∀ i : Fin S.h, |mean d (S.phases i) (retained d P) n - n*rate d P| ≤ B := by
  have lets (b : Bool) : 0<mass P [b] := by
    by_contra! h
    have z := BDC.Variational.unary_rate hd.le hd1.le P hp b (le_antisymm h (P _).property.1)
    linarith
  let Q := retained d P
  let f := mean d P Q
  have hQ := S.retained_positive hd hd1 hp lets
  obtain ⟨K,hK,prod⟩ := product_constant hd hd1 S hp lets
  obtain ⟨D,hD,cuts⟩ := S.uniform_seam hd hd1 hp lets (S.genuine hd hd1 hp lets positive)
  let L := bits K + D
  have hl : 0≤L := add_nonneg (div_nonneg (Real.log_nonneg hK) (Real.log_nonneg (by norm_num))) hD
  have defect (n m : ℕ) : |f (n+m)-f n-f m|≤L := by
    have pairs := abs_le.mp (mean_defect hd.le hd1.le P hp Q hQ K (zero_lt_one.trans_le hK) prod n m)
    have ub := cuts n m
    have lb := seam_nonneg hd.le hd1.le P n m
    dsimp [f,L]
    exact abs_le.mpr ⟨by linarith [pairs.1],by linarith [pairs.2]⟩
  obtain ⟨a,close⟩ := BDC.PeriodicScore.slope_of_defect f hl defect
  have approx : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 a) := by
    have van := tendsto_const_div_atTop_nhds_zero_nat L
    have low := (tendsto_const_nhds (x:=a)).sub van
    have high := (tendsto_const_nhds (x:=a)).add van
    simp only [sub_zero,add_zero] at low high
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    all_goals
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have p : (0:ℝ)<n := Nat.cast_pos.mpr hn
      obtain ⟨lb,ub⟩ := abs_le.mp (close n)
      first
      | apply (le_div_iff₀ p).mpr; rw [sub_mul,div_mul_cancel₀ _ p.ne']; linarith
      | apply (div_le_iff₀ p).mpr; rw [add_mul,div_mul_cancel₀ _ p.ne']; linarith
  have slope := tendsto_nhds_unique approx (mean_tends_rate_positive hd hd1 P hp hQ)
  obtain ⟨E,hE,phase⟩ := phase_mean_comparison hd hd1 S hp lets hQ
  refine ⟨L+E,add_nonneg hl hE,fun n => ?_⟩
  have main := close n
  rw [slope] at main
  refine ⟨main.trans (by linarith),fun i => ?_⟩
  calc
    _ ≤ |mean d (S.phases i) Q n-f n| + |f n-n*rate d P| := abs_sub_le _ _ _
    _ ≤ L+E := by linarith [phase i n]

open BDC.PeriodicRow BDC.PeriodicScore

/-- The probability reference includes the binomial mass at the actual output
length. This KL is valid even if the periodic source omits an entire symbol. -/
theorem periodic_divergence {d : ℝ} (hd : 0<d) (hd1 : d<1) (V : Orbit) :
    ∃ B : ℝ, ∀ n : ℕ,
      let x := raw V 0 n
      let q := fun y : Word => binMass d (1-d) n y.length * orbitTrace V d y
      0 ≤ divergenceBits n (row d (1-d) x) q ∧ divergenceBits n (row d (1-d) x) q ≤ B := by
  obtain ⟨C,upper⟩ := penalty_upper V hd hd1
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(C+Real.log 4+1)/Real.log 2,fun n => ?_⟩
  let x := raw V 0 n
  let w := row d (1-d) x
  let b := binMass d (1-d) n
  let q := fun y : Word => b y.length * orbitTrace V d y
  have len : x.length=n := raw_len ..
  have split := expect_congr_sublist d (1-d) x (fun y => bits (w y)-bits (q y))
    (fun y => ((Real.log (w y)-Real.log (orbitTrace V d y)) + Real.log (b y.length)*(-1))*(Real.log 2)⁻¹)
    (by
      intro y hy
      have bp : 0<b y.length := by
        rw [show b y.length=binMass d (1-d) n y.length by rfl,←row_replicate d (1-d) n y.length false]
        exact (row_pos_iff_sublist d (1-d) hd (sub_pos.mpr hd1) _ _).mpr
          (List.replicate_sublist_replicate false |>.mpr (len ▸ hy.length_le))
      have wp := (row_pos_iff_sublist d (1-d) hd (sub_pos.mpr hd1) _ _).mpr hy
      have cmp := periodic_row_bound V hd hd1 0 n V.hpos y
      have ht : 0 < 1-d^V.h := sub_pos.mpr (pow_lt_one₀ hd.le hd1 V.hpos.ne')
      have coeff : 0 ≤ (V.h:ℝ)*(1-d^V.h)/((1-d)*Real.sqrt (min (d^V.h) (1-d^V.h))) := by positivity
      have pos : 0 < orbitTrace V d y := by
        by_contra! h
        have non := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos coeff h) (Real.sqrt_nonneg (y.length+1))
        exact wp.not_ge (cmp.trans non)
      simp only [q,bits,Real.log_mul bp.ne' pos.ne',div_eq_mul_inv];ring)
  have identity : divergenceBits n w q = (penalty V d n-countExpect d (1-d) n (fun k => Real.log (b k)))/Real.log 2 := by
    unfold divergenceBits
    rw [←len,sum_row_mul,split,expect_mul_right,expect_add,expect_mul_right,expect_length d (1-d) x (fun k => Real.log (b k)),len]
    change (penalty V d n+_* (-1))*_=(_-_)/_
    ring
  have lo := penalty_lower V hd hd1 n
  have hi := upper n
  have ent := BDC.BinomialEntropy.entropy_upper hd.le (sub_nonneg.mpr hd1.le) (by ring) n
  change 0 ≤ divergenceBits n w q ∧ divergenceBits n w q ≤ _
  rw [identity]
  constructor
  · apply div_nonneg _ l2.le;exact sub_nonneg.mpr lo
  · apply (div_le_div_iff_of_pos_right l2).mpr;dsimp only [b];linarith

/-- The binomial survivor-count entropy at fixed interior retention has the
half-logarithmic asymptotic, in nats, uniformly over positive sample lengths. -/
theorem binomial_entropy {d : ℝ} (hd : 0<d) (hd1 : d<1) :
    ∃ B : ℝ, 0≤B ∧ ∀ n : ℕ,
      |(-countExpect d (1-d) n (fun k => Real.log (binMass d (1-d) n k))) - Real.log (n+1:ℝ)/2| ≤ B := by
  let unary : Orbit := ⟨1,by decide,fun _ => false,fun _ => rfl⟩
  obtain ⟨C,hi⟩ := penalty_upper unary hd hd1
  refine ⟨|C|+Real.log 4+1,by positivity,fun n => ?_⟩
  have L := penalty_lower unary hd hd1 n
  have U := BDC.BinomialEntropy.entropy_upper hd.le (sub_nonneg.mpr hd1.le) (by ring) n
  exact abs_le.mpr ⟨by linarith [hi n,le_abs_self C,Real.log_nonneg (by norm_num : (1:ℝ)≤4)],
    by linarith [abs_nonneg C]⟩

end
end BDC.ManuscriptScores
