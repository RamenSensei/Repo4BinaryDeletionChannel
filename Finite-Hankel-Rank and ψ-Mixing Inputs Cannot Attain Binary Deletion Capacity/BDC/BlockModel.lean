import BDC.MinimalRealization

/-! Reachable, observable real models on the full alphabet of binary p-blocks. -/
namespace BDC.BlockProjection
open Matrix Submodule Set BDC.Information
noncomputable section

abbrev BWord (p : ℕ) := List (Raw p)
def prodWord {p r : ℕ} (A : Raw p → Matrix (Fin r) (Fin r) ℝ) (w : BWord p) := (w.map A).prod

structure Model (p r : ℕ) (m : BWord p→ℝ) where
  α : Fin r→ℝ
  β : Fin r→ℝ
  A : Raw p → Matrix (Fin r) (Fin r) ℝ
  repr (w) : m w=dotProduct α ((prodWord A w).mulVec β)
  reach : span ℝ (range fun v => (prodWord A v).mulVec β)=⊤
  see (f) : (∀ u, dotProduct α ((prodWord A u).mulVec f)=0) → f=0

end
end BDC.BlockProjection
