import BDC.BinaryClock

/-! A rank-four signed realization of a four-letter law gives a finite signed
realization of the stationary binary encoding. The state dictionary records the
clock phase, current letter and original linear state. -/
namespace BDC.BinaryClockRank
open BDC.Cylinders BDC.BinaryClock Matrix Finset
noncomputable section

private abbrev State := (Phase × Letter) → (Letter → ℝ)
private def slot (s : Phase) (a : Letter) : State →ₗ[ℝ] (Letter → ℝ) := LinearMap.proj (s,a)

private def step (M : Letter → Matrix Letter Letter ℝ) (b : Bool) : State →ₗ[ℝ] State :=
  LinearMap.pi fun sa => if b = bit sa.2 sa.1 then
    if h : sa.1.val+1<8 then slot ⟨sa.1.val+1,h⟩ sa.2
    else (Matrix.mulVecLin (M sa.2)).comp (∑ a',slot 0 a')
    else 0

private theorem step_apply (M : Letter → Matrix Letter Letter ℝ) (b : Bool)
    (f : State) (s : Phase) (a : Letter) :
    step M b f (s,a) = if b=bit a s then
      if h : s.val+1<8 then f (⟨s.val+1,h⟩,a)
      else (M a).mulVec (∑ a', f (0,a')) else 0 := by
  by_cases e : b=bit a s <;> by_cases q : s.val+1<8 <;>
    simp [step, e, q, slot]
  exact (map_sum (Matrix.mulVecLin (M a)) (fun a' : Letter => f (0,a')) univ).symm

private def run (M : Letter → Matrix Letter Letter ℝ) : Word → State →ₗ[ℝ] State
  | [] => LinearMap.id
  | b::w => (step M b).comp (run M w)

private theorem run_append (M : Letter → Matrix Letter Letter ℝ) (u v : Word) :
    run M (u++v)=(run M u).comp (run M v) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append,run,ih,LinearMap.comp_assoc]

private def readPast (α : Letter → ℝ) (M : Letter → Matrix Letter Letter ℝ) (past : List Letter) :
    (Letter → ℝ) →ₗ[ℝ] ℝ :=
  (dotProductBilin ℝ ℝ α).comp (Matrix.mulVecLin ((past.map M).prod))

private theorem read_extend (α : Letter → ℝ) (M : Letter → Matrix Letter Letter ℝ)
    (past : List Letter) (a : Letter) (f : Letter → ℝ) :
    readPast α M past ((M a).mulVec f) = readPast α M (past++[a]) f := by
  simp [readPast, List.map_append, Matrix.mulVec_mulVec]

private def terminal (M : Letter → Matrix Letter Letter ℝ) (β : Letter → ℝ) : State :=
  fun sa => (M sa.2).mulVec β

private theorem weight_read (law : List Letter → ℝ) (α β : Letter → ℝ)
    (M : Letter → Matrix Letter Letter ℝ)
    (repr : ∀ w, law w = dotProduct α (((w.map M).prod).mulVec β))
    (past : List Letter) (s : Phase) (a : Letter) (w : Word) :
    weight law past s a w = readPast α M past ((run M w (terminal M β)) (s,a)) := by
  induction w generalizing past s a with
  | nil =>
    change law (past++[a]) = readPast α M past ((M a).mulVec β)
    rw [read_extend];exact repr _
  | cons b w ih =>
    simp only [weight,run,LinearMap.comp_apply,step_apply]
    by_cases e : b=bit a s
    · by_cases q : s.val+1<8
      · simpa only [e, q, ↓reduceIte, ↓reduceDIte] using ih past ⟨s.val+1,q⟩ a
      · simp only [e, q, ↓reduceIte, ↓reduceDIte, read_extend, map_sum]
        exact sum_congr rfl fun a' _ => ih _ 0 a'
    · simp [e]

private def observe (α : Letter → ℝ) (M : Letter → Matrix Letter Letter ℝ) : State →ₗ[ℝ] ℝ :=
  (8 : ℝ)⁻¹ • (∑ s : Phase,∑ a : Letter,(readPast α M []).comp (slot s a))

private theorem observed (law : List Letter → ℝ) (α β : Letter → ℝ)
    (M : Letter → Matrix Letter Letter ℝ)
    (repr : ∀ w, law w = dotProduct α (((w.map M).prod).mulVec β)) (w : Word) :
    prob law w = observe α M (run M w (terminal M β)) := by
  simp only [prob, weight_read law α β M repr, observe, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.sum_apply, LinearMap.comp_apply, slot, LinearMap.proj_apply, div_eq_mul_inv]
  ring

/-- The synchronized eight-bit encoding of a law with a rank-four signed
representation has binary word Hankel rank at most 128. -/
theorem bound (law : List Letter → ℝ) (α β : Letter → ℝ) (M : Letter → Matrix Letter Letter ℝ)
    (repr : ∀ w, law w = dotProduct α (((w.map M).prod).mulVec β)) (P : Family)
    (encoded : ∀ w, mass P w = prob law w) : (hankelMatrix P).cRank ≤ (128 : ℕ) := by
  let T : State →ₗ[ℝ] (Word→ℝ) := LinearMap.pi fun u => (observe α M).comp (run M u)
  have cols : Set.range (hankelMatrix P).col ⊆ LinearMap.range T := by
    rintro _ ⟨v,rfl⟩
    refine ⟨run M v (terminal M β),?_⟩
    funext u
    change observe α M (run M u (run M v (terminal M β))) = mass P (u++v)
    rw [encoded,observed law α β M repr,run_append];rfl
  calc
    _ ≤ Module.rank ℝ (LinearMap.range T) := Submodule.rank_mono (Submodule.span_le.mpr cols)
    _ ≤ Module.rank ℝ State := rank_range_le _
    _ = _ := by norm_num [State, rank_fun]

end
end BDC.BinaryClockRank
