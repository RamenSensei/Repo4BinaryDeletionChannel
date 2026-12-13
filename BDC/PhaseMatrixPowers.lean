import BDC.MinimalRealization
import BDC.SpectralPhases

/-! The matrix correlations in the same phase clock as the original stationary
two-sided process. Minimality extends exponential convergence on ordinary word
pairs to every entry of the total matrix. -/
namespace BDC.PhaseMatrixPowers
open BDC.Cylinders BDC.HiddenMarkov BDC.Source BDC.TwoSided BDC.ExteriorAtoms
open BDC.SpectralPhases Matrix Submodule Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology
noncomputable section

def total {r : ℕ} (A : Bool → Matrix (Fin r) (Fin r) ℝ) := A false+A true

theorem word_power {r : ℕ} (A : Bool → Matrix (Fin r) (Fin r) ℝ) (k : ℕ) :
    (total A)^k=∑ b : BDC.Information.Raw k,matrixWord A (List.ofFn b) := by
  induction k with
  | zero => simp [matrixWord]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => Bool)
    rw [pow_succ',ih,total,add_mul,←e.sum_comp,Fintype.sum_prod_type]
    simp [e,Fin.consEquiv_apply,List.ofFn_succ,matrixWord,Finset.mul_sum,add_comm]

theorem joint_power {r : ℕ} {P : Family} (α β : Fin r→ℝ) (A : Bool→Matrix (Fin r) (Fin r) ℝ)
    (repr : ∀ w,mass P w=dotProduct α ((matrixWord A w).mulVec β)) (g : ℕ) (u v : Word) :
    joint P g u v=dotProduct (vecMul α (matrixWord A u)) (((total A)^g).mulVec ((matrixWord A v).mulVec β)) := by
  simp only [joint,word_power,sum_mulVec,dotProduct_sum]
  apply Finset.sum_congr rfl;intro w _
  rw [←dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,←append,←append]
  exact repr _

private def geolim (ρ : ℝ) : Submodule ℝ (ℕ→ℝ) where
  carrier := {f | ∃ l C : ℝ, 0≤C ∧ ∀ j, |f j-l|≤C*ρ^j}
  zero_mem' := ⟨0,0,le_rfl,by simp⟩
  add_mem' := by
    rintro f g ⟨a,A,Ann,hA⟩ ⟨b,B,Bnn,hB⟩
    refine ⟨a+b,A+B,add_nonneg Ann Bnn,fun j=>?_⟩
    change |(f j+g j)-(a+b)|≤_
    rw [show (f j+g j)-(a+b)=(f j-a)+(g j-b) by ring,add_mul]
    exact (abs_add_le ..).trans (add_le_add (hA j) (hB j))
  smul_mem' := by
    rintro c f ⟨a,A,nn,hh⟩
    refine ⟨c*a,|c| * A,mul_nonneg (abs_nonneg _) nn,fun j=>?_⟩
    change |c*f j-c*a|≤_
    rw [←mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh j) (abs_nonneg _)

theorem word_sequence {μ : ProbabilityMeasure Path} (pres : MeasurePreserving shift μ μ)
    {s : ℕ} (S : Phases μ s) (u v : Word) :
    ∃ l C : ℝ, 0≤C ∧ ∀ j : ℕ, |joint (PathResults.law μ) (S.p*j) u v-l|≤C*S.ρ^j := by
  let L := word (0-u.length) u
  let R (j : ℕ) := word (S.p*j:ℕ) v
  let δ (i : Fin S.p) := cond (μ:Measure Path) (S.event i)
  have mL := measurable_word (0-u.length) u
  have mR (j : ℕ) := measurable_word (S.p*j:ℕ) v
  have hh (i : Fin S.p) (j : ℕ) : (δ i).real (R j)=(δ i).real (R 0) := by
    have comp (n : ℕ) : ray 0 ∘ shift^[n]=ray n := by
      funext x k
      have off (x : Path) (t : ℤ) (m : ℕ) : (shift^[m] x) t=x (t+m) := by
        induction m generalizing t with
        | zero => simp
        | succ m ih => rw [Function.iterate_succ_apply'];change (shift^[m] x) (t+1)=_;rw [ih];push_cast;congr 1;ring
      change (shift^[n] x) (0+k)=x (n+k)
      rw [off];congr 1;push_cast;ring
    have pre : shift^[S.p*j] ⁻¹' R 0=R j := by
      simp only [R,word,mul_zero,Nat.cast_zero,←preimage_comp,comp]
    have st := (S.stationary i).iterate j
    rw [←Function.iterate_mul] at st
    rw [←pre];exact st.measureReal_preimage (mR 0).nullMeasurableSet
  let a (i : Fin S.p) := (δ i).real L*(δ i).real (R 0)
  let c := (∑ i,a i)/S.p
  have pp : (0:ℝ)<S.p := Nat.cast_pos.mpr S.positive
  have non : ∀ i,0≤a i := fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg
  refine ⟨c,S.K*c,mul_nonneg S.prefactor.le (div_nonneg (Finset.sum_nonneg fun i _=>non i) pp.le),fun j=>?_⟩
  have J := pair (μ:Measure Path) _ (PathResults.all_marginals μ pres) (0-u.length) (S.p*j) u v
  simp only [sub_add_cancel,zero_add] at J
  rw [←J,S.average _ (mL.inter (mR j))]
  change |(∑ i,(δ i).real (L∩R j))/S.p-(∑ i,a i)/S.p|≤_
  rw [←sub_div,abs_div,abs_of_pos pp,div_le_iff₀ pp,←Finset.sum_sub_distrib]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i,S.K*S.ρ^j*a i := by
      apply Finset.sum_le_sum;intro i _
      have h := S.relative i 0 j L (R j) (by simpa only [Int.mul_zero] using Exterior.past_meas_word 0 u)
        (by rw [show (S.p:ℤ)*0+(S.p*j:ℕ)=(S.p*j:ℕ) by ring];exact Exterior.future_meas_word _ v)
      dsimp only at h
      change |(δ i).real (L∩R j)-(δ i).real L*(δ i).real (R j)| ≤ S.K*S.ρ^j*(δ i).real L*(δ i).real (R j) at h
      rw [hh] at h;simpa only [a,mul_assoc] using h
    _ = _ := by rw [←Finset.mul_sum];unfold c;field_simp <;> ring

/-- Along multiples of the phase period the power of the minimal total matrix
converges exponentially in every entry, with a single constant. -/
theorem geometric {μ : ProbabilityMeasure Path} (pres : MeasurePreserving shift μ μ)
    {s : ℕ} (S : Phases μ s) {r : ℕ} (α β : Fin r→ℝ) (A : Bool → Matrix (Fin r) (Fin r) ℝ)
    (repr : ∀ w,mass (PathResults.law μ) w=dotProduct α ((matrixWord A w).mulVec β))
    (reach : span ℝ (range (fun v => (matrixWord A v).mulVec β))=⊤)
    (see : ∀ f, (∀ u, dotProduct α ((matrixWord A u).mulVec f)=0) → f=0) :
    ∃ L : Matrix (Fin r) (Fin r) ℝ, ∃ C : ℝ, 0≤C ∧ ∀ j : ℕ, ∀ i k,
      |((total A)^(S.p*j)) i k-L i k|≤C*S.ρ^j := by
  let row (u : Word) := vecMul α (matrixWord A u)
  have rows : span ℝ (range row)=⊤ := by
    apply (span_flip_eq_top_iff_linearIndependent (f:=Function.swap row)).mpr
    apply Fintype.linearIndependent_iff.mpr
    intro f h i
    have z := see f fun w => by
      rw [dotProduct_mulVec]
      simpa only [dotProduct,row,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.swap,Pi.zero_apply,mul_comm] using congrFun h w
    exact congrFun z i
  let sand (a b : Fin r→ℝ) (j : ℕ) := dotProduct a (((total A)^(S.p*j)).mulVec b)
  have base (u v : Word) : sand (row u) ((matrixWord A v).mulVec β)∈geolim S.ρ := by
    obtain ⟨l,C,nn,bd⟩ := word_sequence pres S u v
    exact ⟨l,C,nn,fun j => by simpa only [joint_power α β A repr] using bd j⟩
  have right (u : Word) (b : Fin r→ℝ) : sand (row u) b∈geolim S.ρ := by
    have hb : b∈span ℝ (range (fun v => (matrixWord A v).mulVec β)) := reach ▸ mem_top
    induction hb using Submodule.span_induction with
    | mem y hy => obtain ⟨v,rfl⟩ := hy; exact base u v
    | zero => simp only [sand,mulVec_zero,dotProduct_zero];exact (geolim S.ρ).zero_mem
    | add f g hf hg iv iw => simp only [sand,mulVec_add,dotProduct_add];exact (geolim S.ρ).add_mem iv iw
    | smul a f hf iv => simp only [sand,mulVec_smul,dotProduct_smul];exact (geolim S.ρ).smul_mem a iv
  have all (a b : Fin r→ℝ) : sand a b∈geolim S.ρ := by
    have ha : a∈span ℝ (range row) := rows ▸ mem_top
    induction ha using Submodule.span_induction with
    | mem y hy => obtain ⟨u,rfl⟩ := hy;exact right u b
    | zero => simp only [sand,zero_dotProduct];exact (geolim S.ρ).zero_mem
    | add f g hf hg iv iw => simp only [sand,add_dotProduct];exact (geolim S.ρ).add_mem iv iw
    | smul c f hf iv => simp only [sand,smul_dotProduct];exact (geolim S.ρ).smul_mem c iv
  have entries (i k : Fin r) : ∃ l C : ℝ, 0≤C ∧ ∀ j : ℕ, |((total A)^(S.p*j)) i k-l|≤C*S.ρ^j := by
    obtain ⟨l,C,nn,h⟩ := all (Pi.single i 1) (Pi.single k 1)
    exact ⟨l,C,nn,fun j=> by simpa [sand,mulVec_single_one,single_dotProduct] using h j⟩
  choose L C nn bd using entries
  refine ⟨L,∑ i,∑ k,C i k,Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => nn i k)),fun j i k=>?_⟩
  have big : ∑ k,C i k ≤ ∑ a,∑ k,C a k := Finset.single_le_sum (s:=Finset.univ) (fun a _ => Finset.sum_nonneg (fun k _ => nn a k)) (Finset.mem_univ i)
  have little := Finset.single_le_sum (s:=Finset.univ) (fun k _ => nn i k) (Finset.mem_univ k)
  exact (bd i k j).trans (mul_le_mul_of_nonneg_right (little.trans big) (pow_nonneg S.decay.1.le _))

end
end BDC.PhaseMatrixPowers
