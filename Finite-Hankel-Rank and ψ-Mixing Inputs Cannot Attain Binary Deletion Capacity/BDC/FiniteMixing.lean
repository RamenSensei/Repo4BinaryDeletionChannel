import BDC.RankProduct
import BDC.Source

/-! TIT §VII.B. Finite word coordinates upgrade pointwise mixing of fixed
cylinder pairs to uniform *relative* product bounds at all gaps large enough.
This isolates the step needed after mixing is established on a phase. -/
namespace BDC.FiniteMixing
open BDC.Cylinders BDC.Source Filter Set
open scoped Topology
noncomputable section

def reversed (P : Family) : Family := fun w => P w.reverse

theorem stationary_reverse (P : Family) (hp : Stationary P) : Stationary (reversed P) := by
  refine ⟨hp.1,fun w => ?_,fun w => ?_⟩
  · simpa [mass,reversed] using hp.2.2 w.reverse
  · simpa [mass,reversed] using hp.2.1 w.reverse

theorem minors_reverse (P : Family) (s : Nat) (hs : MinorsVanish s P) :
    MinorsVanish s (reversed P) := by
  intro u v
  have h := hs (List.reverse ∘ v) (List.reverse ∘ u)
  rw [← Matrix.det_transpose] at h
  convert h using 2
  ext i j
  simp [hankelMinor,mass,reversed]

private theorem row_coordinates (P : Family) (hp : Stationary P) (s : Nat) (hs : MinorsVanish s P) :
    ∃ (m : Nat) (row : Fin m → Word) (wgt : Word → Fin m → ℝ) (B : Fin m → ℝ),
      (∀ i, 0 ≤ B i) ∧ (∀ i u, |wgt u i| ≤ B i * mass P u) ∧
      ∀ u v, mass P (u ++ v) = ∑ i, mass P (row i ++ v) * wgt u i := by
  obtain ⟨m,c,w,B,hB,hw,eq⟩ := finite_column_coordinates _ (stationary_reverse P hp) s (minors_reverse P s hs)
  refine ⟨m,List.reverse ∘ c,fun u => w u.reverse,B,hB,fun i u => ?_,fun u v => ?_⟩
  · simpa [mass,reversed] using hw i u.reverse
  · simpa [mass,reversed] using eq v.reverse u.reverse

def defect (P : Family) (j : Nat) (u v : Word) : ℝ := joint P j u v - mass P u * mass P v

private theorem defect_col (P : Family) {n : Nat} (c : Fin n → Word) (W : Word → Fin n → ℝ)
    (pair : ∀ u v, mass P (u ++ v) = ∑ i, mass P (u ++ c i) * W v i) (j : Nat) (u v : Word) :
    defect P j u v = ∑ i, defect P j u (c i) * W v i := by
  have J : joint P j u v = ∑ i, joint P j u (c i) * W v i := by
    unfold joint
    conv_lhs => arg 2; ext z; rw [pair (u ++ List.ofFn z) v]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  have V : mass P v = ∑ i, mass P (c i) * W v i := by simpa using pair [] v
  simp only [defect, J, V, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc]

private theorem defect_row (P : Family) {m : Nat} (r : Fin m → Word) (W : Word → Fin m → ℝ)
    (pair : ∀ u v, mass P (u ++ v) = ∑ i, mass P (r i ++ v) * W u i) (j : Nat) (u v : Word) :
    defect P j u v = ∑ i, defect P j (r i) v * W u i := by
  have J : joint P j u v = ∑ i, joint P j (r i) v * W u i := by
    unfold joint
    conv_lhs => arg 2; ext z; rw [List.append_assoc, pair u (List.ofFn z ++ v)]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul,List.append_assoc]
  have U : mass P u = ∑ i, mass P (r i) * W u i := by simpa using pair u []
  simp only [defect, J, U, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem sum_bound {n : Nat} (e w B : Fin n → ℝ) (t p : ℝ)
    (he : ∀ i, |e i| ≤ t) (hw : ∀ i, |w i| ≤ B i * p) :
    |∑ i, e i * w i| ≤ t * (∑ i, B i) * p := by
  calc
    _ ≤ ∑ i, |e i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, t * (B i * p) := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (he i) (hw i) (abs_nonneg _) ((abs_nonneg _).trans (he i))
    _ = _ := by simp [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-- Fixed-word mixing suffices in finite rank, with no uniformity assumption
on the speed of convergence across words. -/
theorem psi_of_pointwise (P : Family) (hp : Stationary P) (s : Nat) (hs : MinorsVanish s P)
    (mix : ∀ u v, Tendsto (fun j => joint P j u v) atTop (𝓝 (mass P u * mass P v))) :
    PsiMixing P := by
  obtain ⟨n,col,cv,C,hC,hcv,cPair⟩ := finite_column_coordinates P hp s hs
  obtain ⟨m,row,ru,B,hB,hru,rPair⟩ := row_coordinates P hp s hs
  intro ε he
  let scale := max 1 ((∑ i, B i) * (∑ l, C l))
  have pos : 0 < scale := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let δ := ε / scale
  have hδ : 0 < δ := div_pos he pos
  have ev : ∀ᶠ j : Nat in atTop, ∀ i : Fin m, ∀ l : Fin n, |defect P j (row i) (col l)| ≤ δ := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro l
    have tend : Tendsto (fun j => |defect P j (row i) (col l)|) atTop (𝓝 0) := by
      simpa [defect] using ((mix (row i) (col l)).sub
        (tendsto_const_nhds (x := mass P (row i) * mass P (col l)))).abs
    exact (tend.eventually_lt_const hδ).mono (fun j hj => hj.le)
  obtain ⟨g,hg⟩ := Filter.eventually_atTop.mp ev
  refine ⟨g,fun j hj u v => ?_⟩
  have colbound (l : Fin n) : |defect P j u (col l)| ≤ δ * (∑ i, B i) * mass P u := by
    rw [defect_row P row ru rPair]
    exact sum_bound _ _ _ _ _ (fun i => hg j hj i l) (fun i => hru i u)
  have control : |defect P j u v| ≤ ε * mass P u * mass P v := by
    rw [defect_col P col cv cPair]
    apply (sum_bound _ _ _ _ _ colbound (fun l => hcv l v)).trans
    have hscale : δ * ((∑ i, B i) * (∑ l, C l)) ≤ ε := by
      exact (mul_le_mul_of_nonneg_left (le_max_right ..) hδ.le).trans_eq (div_mul_cancel₀ ε pos.ne')
    calc
      _ = (δ * ((∑ i, B i) * (∑ l, C l))) * mass P u * mass P v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hscale (P u).property.1) (P v).property.1
  obtain ⟨low,high⟩ := abs_le.mp control
  unfold defect at low high
  constructor <;> linarith

end
end BDC.FiniteMixing
