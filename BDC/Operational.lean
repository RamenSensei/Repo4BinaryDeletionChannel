import BDC.Capacity

/-! Operational fixed-raw-length binary codes for the unmarked deletion
channel. Messages are equiprobable and the deterministic decoder sees only
the finite survivor word. -/
namespace BDC.Operational
open BDC.Channel BDC.Information BDC.Rate Filter
noncomputable section

def avgError (d : ℝ) {n M : ℕ} (enc : Fin M → Raw n) (dec : Word → Fin M) : ℝ :=
  (∑ j, expect d (1-d) (List.ofFn (enc j)) (fun y => if dec y = j then 0 else 1)) / M

/-- All sufficiently large block lengths admit codes meeting both
tolerances, with logarithmic rates measured in bits per raw channel use. -/
def Achievable (d R : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, 0<M ∧
    ∃ enc : Fin M → Raw n, ∃ dec : Word → Fin M, avgError d enc dec ≤ ε ∧ R-ε ≤ bits M/n

def operationalCapacity (d : ℝ) : ℝ := sSup {R | Achievable d R}

end
end BDC.Operational
