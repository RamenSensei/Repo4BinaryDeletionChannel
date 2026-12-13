import BDC.Source
import BDC.Edits
import BDC.HankelRank

/-! Block information, the information rate, and the block capacity expression
for the actual unmarked binary deletion channel. -/
namespace BDC.Rate
open BDC.Cylinders BDC.Source BDC.Information
open Set Filter
open scoped BigOperators Topology
noncomputable section

def blockInfo (d : ℝ) (P : Family) (n : ℕ) : ℝ := mutualInfoBits d (1-d) (marginal P n)

def rate (d : ℝ) (P : Family) : ℝ := ⨅ n : ℕ, blockInfo d P (n+1) / (n+1 : ℝ)

def InputLaw (n : ℕ) := {p : Raw n → ℝ // (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}

def blockCapacity (d : ℝ) (n : ℕ) : ℝ :=
  ⨆ p : InputLaw n, mutualInfoBits d (1-d) p.val

/-- The block expression for capacity. The limsup also exists as a total
operation before the separate convergence theorem for block optima is proved. -/
def capacity (d : ℝ) : ℝ := limsup (fun n : ℕ => blockCapacity d (n+1) / (n+1 : ℝ)) atTop

private theorem sumWords_nonneg (n : ℕ) (f : Channel.Word → ℝ) (h : ∀ w, 0 ≤ f w) :
    0 ≤ Channel.sumWords n f := by
  induction n generalizing f with
  | zero => exact h []
  | succ n ih =>
    exact add_nonneg (add_nonneg (h []) (ih _ fun w => h (false :: w)))
      (ih _ fun w => h (true :: w))

theorem mutualInfo_nonneg {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) {n : ℕ}
    (p : Raw n → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) : 0 ≤ mutualInfoBits d r p := by
  apply sumWords_nonneg
  intro y
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  apply sub_nonneg.mpr
  simpa only [smul_eq_mul, outputMass] using
    Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := p)
      (p := fun x => Channel.row d r (List.ofFn x) y) (fun x _ => hp x) h1
      (fun x _ => Channel.row_nonneg d r hd hr (List.ofFn x) y)

private theorem sumWords_continuous {T : Type*} [TopologicalSpace T] (n : ℕ)
    (f : T → Channel.Word → ℝ) (h : ∀ y, Continuous (fun t => f t y)) :
    Continuous (fun t => Channel.sumWords n (f t)) := by
  induction n generalizing f with
  | zero => exact h []
  | succ n ih =>
    exact ((h []).add (ih _ fun w => h (false :: w))).add (ih _ fun w => h (true :: w))

theorem continuous_mutualInfoBits (d r : ℝ) (n : ℕ) :
    Continuous (fun p : Raw n → ℝ => mutualInfoBits d r p) := by
  apply sumWords_continuous
  intro y
  apply Continuous.div_const
  apply Continuous.sub
  · apply Real.continuous_negMulLog.comp
    exact continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const
  · exact continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const

theorem continuous_blockInfo (d : ℝ) (n : ℕ) : Continuous (fun P => blockInfo d P n) :=
  (continuous_mutualInfoBits d (1-d) n).comp
    (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply (List.ofFn x)))

theorem rate_usc {d : ℝ} (hd : 0 ≤ d) (h1 : d ≤ 1) :
    UpperSemicontinuousOn (rate d) {P | Stationary P} := by
  apply upperSemicontinuousOn_ciInf
  · intro P hP
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (mutualInfo_nonneg hd (sub_nonneg.mpr h1)
      _ (marginal_nonneg P _) (marginal_total P hP _)) (by positivity)
  · intro n
    exact ((continuous_blockInfo d _).div_const _).continuousOn.upperSemicontinuousOn

/-- For the actual rate, the only missing input to the uniform gap implication
is strict nonattainment at every stationary source in the rank class. -/
theorem rankGap_of_strict {d : ℝ} (hd : 0 ≤ d) (h1 : d ≤ 1) (s : ℕ)
    (strict : ∀ P, Stationary P → MinorsVanish s P → rate d P < capacity d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ P, Stationary P → MinorsVanish s P → rate d P ≤ capacity d - κ :=
  uniform_gap_of_pointwise s (rate d) (capacity d) ((rate_usc hd h1).mono (fun _ h => h.1)) strict

end
end BDC.Rate
