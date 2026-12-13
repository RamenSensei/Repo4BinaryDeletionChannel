import BDC.Thinning

/-! A stationary binary factor of iid geometric hidden states. Consecutive
states i,j emit true precisely when j=i+1. A single unspecified output bit
separates the hidden states used on its two sides. -/
namespace BDC.OneDependentExample
open BDC.Cylinders BDC.Source BDC.Thinning Filter Finset
open scoped ENNReal BigOperators Topology
noncomputable section

private def h : E := 2⁻¹
private theorem h_pos : 0<h := by norm_num [h]
private theorem h_lt : h<1 := by norm_num [h]
private def wt (j : ℕ) : E := (1-h)*h^j
private theorem wt_pos (j : ℕ) : 0<wt j := ENNReal.mul_pos_iff.mpr ⟨tsub_pos_of_lt h_lt,ENNReal.pow_pos h_pos _⟩
private def avg (f : ℕ → E) := ∑' i : ℕ,wt i*f i
private theorem avg_const (c : E) : avg (fun _=>c)=c := by
  rw [avg,ENNReal.tsum_mul_right,show ∑' i : ℕ,wt i=1 from geometric_weights _ h_lt,one_mul]

private def K (b : Bool) (i j : ℕ) : E := if decide (j=i+1)=b then wt j else 0
private theorem splitK (i j : ℕ) : K false i j+K true i j=wt j := by
  by_cases e : j=i+1 <;> simp [K,e]
private def run : Word → (ℕ→E) → ℕ → E
  | [],f,i => f i
  | b::u,f,i => ∑' j : ℕ,K b i j*run u f j
private theorem run_append (u v : Word) (f : ℕ→E) (i : ℕ) :
    run (u++v) f i=run u (run v f) i := by
  induction u generalizing i with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append,run,ih]
private theorem run_add (u : Word) (f g : ℕ→E) (i : ℕ) :
    run u f i + run u g i=run u (fun j=>f j+g j) i := by
  induction u generalizing i with
  | nil => rfl
  | cons b u ih => simp only [run,←ENNReal.tsum_add,←mul_add,ih]
private theorem run_mul (u : Word) (f : ℕ→E) (c : E) (i : ℕ) :
    run u (fun j=>f j*c) i=run u f i*c := by
  induction u generalizing i with
  | nil => rfl
  | cons b u ih => simp only [run,ih,←mul_assoc,ENNReal.tsum_mul_right]
private theorem splitrun (f : ℕ→E) (i : ℕ) :
    (∑' j : ℕ,K false i j*f j)+(∑' j : ℕ,K true i j*f j)=avg f := by
  simp only [avg,←ENNReal.tsum_add,←add_mul,splitK]
private def one : ℕ→E := fun _=>1
private def prob (u : Word) : E := avg (run u one)
private theorem left (u : Word) : prob (false::u)+prob (true::u)=prob u := by
  change (∑' i : ℕ,wt i*run (false::u) one i)+(∑' i : ℕ,wt i*run (true::u) one i)=_
  rw [←ENNReal.tsum_add]
  simp only [←mul_add,run,splitrun]
  exact avg_const _
private theorem single_gap (u v : Word) :
    prob (u++false::v)+prob (u++true::v)=prob u*prob v := by
  change (∑' i : ℕ,wt i*run (u++false::v) one i)+(∑' i : ℕ,wt i*run (u++true::v) one i)=_
  rw [←ENNReal.tsum_add]
  simp only [←mul_add,run_append,run_add,run,splitrun]
  have t (i : ℕ) : run u (fun _=>prob v) i = run u one i *prob v := by
    simpa only [one,one_mul] using run_mul u one (prob v) i
  change (∑' i : ℕ,wt i*run u (fun _=>prob v) i)=_
  simp only [t,←mul_assoc,ENNReal.tsum_mul_right]; rfl
private theorem empty : prob []=1 := avg_const 1
private theorem right (u : Word) : prob (u++[false])+prob (u++[true])=prob u := by
  simpa only [empty,mul_one] using single_gap u []
private theorem prob_le (u : Word) : prob u ≤ 1 := by
  induction u with
  | nil => exact empty.le
  | cons b u ih =>
    rw [←left u] at ih
    cases b
    · exact (self_le_add_right _ _).trans ih
    · exact (self_le_add_left _ _).trans ih
private theorem finite (u : Word) : prob u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le u)

def source : Family := fun u=>⟨(prob u).toReal,ENNReal.toReal_nonneg,by
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le u)⟩

theorem stationary : Stationary source := by
  refine ⟨by change (prob []).toReal=1;rw [empty,ENNReal.toReal_one],?_,?_⟩
  · intro u;change (prob u).toReal=_
    rw [←left u,ENNReal.toReal_add (finite _) (finite _)];rfl
  · intro u;change (prob u).toReal=_
    rw [←right u,ENNReal.toReal_add (finite _) (finite _)];rfl

theorem independent : ProductBounds source 1 1 1 := by
  intro j hj u v
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hj
  have W : exactSum (1+n) (fun z=>prob (u++z++v))=prob u*prob v := by
    rw [Nat.add_comm 1 n]
    change exactSum n (fun z=>prob ((u++false::z)++v)) + exactSum n (fun z=>prob ((u++true::z)++v))=_
    simp only [←exactSum_add,List.append_assoc,List.cons_append,single_gap,exactSum_smul,exactSum_left n prob left v]
  rw [exactSum_fin] at W
  have R := congrArg ENNReal.toReal W
  rw [ENNReal.toReal_sum (fun _ _=>finite _),ENNReal.toReal_mul] at R
  change 1*mass source u*mass source v ≤ joint source (1+n) u v ∧ _
  change 1*(prob u).toReal*(prob v).toReal ≤ _ ∧ _ ≤ 1*(prob u).toReal*(prob v).toReal
  rw [one_mul]; exact ⟨R.symm.le,R.le⟩

private theorem run_true (u : Word) (f : ℕ→E) (i : ℕ) :
    run (true::u) f i=wt (i+1)*run u f (i+1) := by
  simp [run,K,ite_mul]
private theorem run_pos (n i : ℕ) : 0<run (List.replicate n true) one i := by
  induction n generalizing i with
  | zero => exact zero_lt_one
  | succ n ih => rw [List.replicate_succ,run_true];exact ENNReal.mul_pos_iff.mpr ⟨wt_pos _,ih _⟩

theorem runs_positive (n : ℕ) : 0<mass source (List.replicate n true) := by
  let u := List.replicate n true
  have bound : wt 0*run u one 0 ≤ prob u := ENNReal.le_tsum 0
  exact ENNReal.toReal_pos ((ENNReal.mul_pos_iff.mpr ⟨wt_pos 0,run_pos n 0⟩).trans_le bound).ne' (finite u)

private theorem run_extend (n i : ℕ) : run (List.replicate (n+1) true) one i =
    run (List.replicate n true) one i*wt (i+n+1) := by
  induction n generalizing i with
  | zero => simp [run_true,one,run]
  | succ n ih =>
    rw [List.replicate_succ (n:=n+1),run_true,ih,List.replicate_succ (n:=n),run_true,←mul_assoc]
    congr 2;omega

private theorem relative (n : ℕ) : prob (List.replicate (n+1) true) ≤ prob (List.replicate n true)*h^n := by
  unfold prob avg
  rw [←ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [run_extend,←mul_assoc]
  apply mul_le_mul_right
  exact (mul_le_of_le_one_left' (show 1-h ≤ 1 by exact tsub_le_self)).trans
    (pow_le_pow_of_le_one (zero_le : (0:E)≤h) h_lt.le (by omega))

theorem run_ratio : Tendsto (fun n : ℕ=>mass source (List.replicate (n+1) true)/mass source (List.replicate n true)) atTop (𝓝 0) := by
  have bound (n : ℕ) : mass source (List.replicate (n+1) true)/mass source (List.replicate n true) ≤ h.toReal^n := by
    apply (div_le_iff₀ (runs_positive n)).mpr
    have H := ENNReal.toReal_mono (ENNReal.mul_ne_top (finite _) (ENNReal.pow_ne_top (by norm_num [h]))) (relative n)
    simpa only [mass,source,ENNReal.toReal_mul,ENNReal.toReal_pow,mul_comm] using H
  apply squeeze_zero (fun n=>div_nonneg (runs_positive _).le (runs_positive _).le) bound
  apply tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg
  norm_num [h,ENNReal.toReal_inv]

end
end BDC.OneDependentExample
