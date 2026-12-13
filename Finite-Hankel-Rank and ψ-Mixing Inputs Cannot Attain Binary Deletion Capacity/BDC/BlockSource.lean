import BDC.Nonstationary
import BDC.BlockLower

/-! A one-sided infinite i.i.d. block process at a known boundary. The hidden
state is just the unconsumed suffix of a sampled block, including the empty
state at a boundary. This realizes an explicit finite Hankel representation. -/
namespace BDC.BlockSource
open BDC.Channel BDC.Information BDC.Rate BDC.Subadditivity BDC.Source BDC.Cylinders
open BDC.ShiftAverage
noncomputable section

/-- Expose the next bit of the current block, sampling a fresh block from p
exactly when no bits remain. -/
def next {n : ℕ} (p : InputLaw (n+1)) (b : Bool) (f : Out n → ℝ) (s : Out n) : ℝ :=
  match word n s with
  | [] => ∑ x : Raw (n+1), if x 0=b then p.val x * f (encode n (List.ofFn fun i => x i.succ)) else 0
  | a::u => if a=b then f (encode n u) else 0

def transfer {n : ℕ} (p : InputLaw (n+1)) (b : Bool) : (Out n → ℝ) →ₗ[ℝ] (Out n → ℝ) where
  toFun := next p b
  map_add' f g := by
    funext s
    change next p b (f+g) s=next p b f s+next p b g s
    cases h : word n s with
    | nil =>
      simp only [next,h,Pi.add_apply]
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl;intro x _;split <;> simp [mul_add]
    | cons a u => by_cases e : a=b <;> simp [next,h,e]
  map_smul' c f := by
    funext s; change next p b (c • f) s = c * next p b f s
    cases h : word n s with
    | nil =>
      simp only [next,h,Pi.smul_apply,smul_eq_mul]
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl;intro x _;split <;> simp [mul_left_comm]
    | cons a u => by_cases e : a=b <;> simp [next,h,e]

def run {n : ℕ} (p : InputLaw (n+1)) : BDC.Channel.Word → (Out n → ℝ) →ₗ[ℝ] (Out n → ℝ)
  | [] => LinearMap.id
  | b::w => (transfer p b).comp (run p w)

theorem run_append {n : ℕ} (p : InputLaw (n+1)) (u v : BDC.Channel.Word) :
    run p (u++v) = (run p u).comp (run p v) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append,run,ih,LinearMap.comp_assoc]

def prob {n : ℕ} (p : InputLaw (n+1)) (s : Out n) (w : BDC.Channel.Word) : ℝ := run p w (fun _ => 1) s

private theorem next_mem {n : ℕ} (p : InputLaw (n+1)) (b : Bool) (f : Out n → ℝ)
    (hf : ∀ s, 0≤f s ∧ f s≤1) (s : Out n) : 0 ≤ next p b f s ∧ next p b f s≤1 := by
  unfold next; cases word n s with
  | nil =>
    constructor
    · exact Finset.sum_nonneg fun x _ => by split <;> first | exact mul_nonneg (p.property.1 x) (hf _).1 | rfl
    · refine (Finset.sum_le_sum (g:=p.val) (fun x _ => ?_)).trans p.property.2.le
      split
      · exact (mul_le_mul_of_nonneg_left (hf _).2 (p.property.1 x)).trans_eq (mul_one _)
      · exact p.property.1 x
  | cons a u => dsimp only; split <;> first | exact hf _ | norm_num

theorem prob_mem {n : ℕ} (p : InputLaw (n+1)) (s : Out n) (w : BDC.Channel.Word) :
    0≤prob p s w ∧ prob p s w≤1 := by
  induction w generalizing s with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons b w ih => exact next_mem p b (fun s => prob p s w) ih s

def source {n : ℕ} (p : InputLaw (n+1)) : Family := fun w =>
  ⟨prob p (encode n []) w,prob_mem p _ w⟩

private theorem outgoing {n : ℕ} (p : InputLaw (n+1)) :
    ((transfer p false) (fun _ => 1)) + ((transfer p true) (fun _ => 1)) = (fun _ => 1) := by
  funext s
  change next p false (fun _=>1) s + next p true (fun _=>1) s = 1
  unfold next; cases word n s with
  | nil =>
    rw [← Finset.sum_add_distrib]
    apply Eq.trans _ p.property.2
    apply Finset.sum_congr rfl; intro x _; cases h : x 0 <;> simp [h]
  | cons b u => cases b <;> norm_num

theorem consistent {n : ℕ} (p : InputLaw (n+1)) : OneSided (mass (source p)) := by
  refine ⟨rfl,fun w => (prob_mem p _ w).1,fun w => ?_⟩
  change run p w (fun _=>1) _ = run p (w++[false]) (fun _=>1) _ + run p (w++[true]) (fun _=>1) _
  rw [run_append,run_append]
  change run p w (fun _=>1) _ =
    run p w ((transfer p false) (fun _=>1)) _ + run p w ((transfer p true) (fun _=>1)) _
  rw [← Pi.add_apply,← map_add,outgoing]

private theorem out_card (n : ℕ) : Fintype.card (Out n)+1=2^(n+1) := by
  induction n with
  | zero => change Fintype.card Unit+1=2^1;decide
  | succ n ih =>
    change Fintype.card (Option (Bool×Out n))+1=2^(n+1+1)
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_bool,pow_succ,← ih];omega

/-- Full infinite word Hankel rank, with the explicit state space of residual
suffixes. In particular it satisfies the m·2^m bound in TIT VIII. -/
theorem rank_bound {n : ℕ} (p : InputLaw (n+1)) :
    (hankelMatrix (source p)).cRank ≤ ((n+1)*2^(n+1) : ℕ) := by
  let T : (Out n→ℝ) →ₗ[ℝ] (BDC.Channel.Word→ℝ) := {
    toFun := fun f w => run p w f (encode n [])
    map_add' := fun f g => funext fun w => by simp
    map_smul' := fun c f => funext fun w => by simp }
  have cols : Set.range ((hankelMatrix (source p)).col) ⊆ LinearMap.range T := by
    rintro _ ⟨w,rfl⟩
    refine ⟨run p w (fun _ => 1),?_⟩
    funext u
    change run p u (run p w (fun _=>1)) (encode n []) = run p (u++w) (fun _=>1) (encode n [])
    rw [run_append];rfl
  have rank := Submodule.rank_mono (Submodule.span_le.mpr cols)
  calc
    _ ≤ Module.rank ℝ (LinearMap.range T) := rank
    _ ≤ Module.rank ℝ (Out n→ℝ) := rank_range_le _
    _ = ↑(Fintype.card (Out n)) := by simp
    _ ≤ _ := by
      exact_mod_cast (show Fintype.card (Out n) ≤ (n+1)*2^(n+1) from
        ((Nat.le_succ _).trans ((out_card n).le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)))))

end
end BDC.BlockSource
