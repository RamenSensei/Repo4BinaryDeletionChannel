import BDC.Paper

/-! A finite hidden-state source has a word Hankel factorization. The argument
also applies to a signed linear realization of the same word probabilities. -/
namespace BDC.HiddenMarkov
open BDC.Cylinders Matrix BDC.Rate

noncomputable section
variable {S : Type} [Fintype S] [DecidableEq S]

def matrixWord (A : Bool → Matrix S S ℝ) : Word → Matrix S S ℝ
  | [] => 1
  | b::w => A b * matrixWord A w

theorem append (A : Bool → Matrix S S ℝ) (u v : Word) :
    matrixWord A (u++v) = matrixWord A u * matrixWord A v := by
  induction u with
  | nil => simp [matrixWord]
  | cons b w ih => simp only [List.cons_append,matrixWord,ih,Matrix.mul_assoc]

/-- Initial row, letter-labelled transitions and a final column evaluate every
word, without a positivity requirement on the chosen representation. -/
theorem rank_bound (P : Family) (start finish : S→ℝ) (A : Bool → Matrix S S ℝ)
    (represented : ∀ w, mass P w=dotProduct start ((matrixWord A w).mulVec finish)) :
    (hankelMatrix P).cRank ≤ Fintype.card S := by
  let T : (S→ℝ) →ₗ[ℝ] (Word→ℝ) :=
    LinearMap.pi fun u => (dotProductBilin ℝ ℝ start).comp (Matrix.mulVecLin (matrixWord A u))
  have cols : Set.range (hankelMatrix P).col ⊆ LinearMap.range T := by
    rintro _ ⟨v,rfl⟩
    refine ⟨(matrixWord A v).mulVec finish,?_⟩
    funext u
    change dotProduct start ((matrixWord A u).mulVec ((matrixWord A v).mulVec finish))=mass P (u++v)
    rw [represented,append,Matrix.mulVec_mulVec]
  calc
    _ ≤ Module.rank ℝ (LinearMap.range T) := Submodule.rank_mono (Submodule.span_le.mpr cols)
    _ ≤ Module.rank ℝ (S→ℝ) := rank_range_le _
    _ = _ := by simp

theorem suboptimal {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family) (hP : Stationary P)
    (start : S→ℝ) (A : Bool → Matrix S S ℝ)
    (hidden : ∀ w, mass P w=dotProduct start ((matrixWord A w).mulVec (fun _=>1))) :
    rate d P < capacity d :=
  Paper.finite_rank_nonattainment d hd hd1 P hP ⟨_,rank_bound P start _ A hidden⟩

end
end BDC.HiddenMarkov
