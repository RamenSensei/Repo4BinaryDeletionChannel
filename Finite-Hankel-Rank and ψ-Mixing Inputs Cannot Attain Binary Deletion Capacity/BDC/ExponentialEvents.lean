import BDC.PhaseExponential
import BDC.Exterior

/-! Passing a uniform aligned cylinder correlation inequality to the full past
and future sigma-algebras of a two-sided phase path. -/
namespace BDC.ExponentialEvents
open BDC.TwoSided BDC.Exterior BDC.ExteriorAtoms BDC.ExteriorSigma BDC.Information BDC.InvariantRank
open BDC.AlignedLaw BDC.PhaseRelative MeasureTheory Set
open scoped BigOperators
noncomputable section

private theorem extend_multiple {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℕ → Bool) (hf : Measurable f) {p : ℕ} (hp : 0<p) (W : Set Ω) (hW : MeasurableSet W)
    (l u : ℝ) (block : ∀ (k : ℕ) (a : Raw (p*k)), let A := (front (p*k) ∘ f) ⁻¹' {a}
      l*μ.real A≤μ.real (A∩W) ∧ μ.real (A∩W)≤u*μ.real A)
    (E : Set Ω) (hE : MeasurableSet[(inferInstance : MeasurableSpace (ℕ→Bool)).comap f] E) :
    l*μ.real E≤μ.real (E∩W) ∧ μ.real (E∩W)≤u*μ.real E := by
  classical
  apply extend μ f hf W hW l u _ E hE
  intro n a
  let N := p*n
  let F := front N ∘ f
  have mF : Measurable F := (measurable_pi_lambda _ (fun j : Fin N => measurable_pi_apply j.val)).comp hf
  let cut (x : Raw N) (i : Fin n) := x ⟨i.val,i.isLt.trans_le (Nat.le_mul_of_pos_left _ hp)⟩
  let S := Finset.univ.filter (fun x : Raw N => cut x=a)
  have eq : (front n ∘ f) ⁻¹' {a} = F ⁻¹' (S:Set _) := by ext x;simp [S,cut,F,front,Function.comp_def];rfl
  let T (a : Raw N) := F ⁻¹' {a}
  have atoms (x : Raw N) : MeasurableSet (T x) := mF (measurableSet_singleton _)
  have U := sum_measureReal_preimage_singleton (μ:=μ) S (f:=F) (fun x _ => atoms x)
  have R := sum_measureReal_preimage_singleton (μ:=μ.restrict W) S (f:=F) (fun x _ => atoms x)
  simp only [measureReal_restrict_apply (mF (Set.Finite.measurableSet (Set.toFinite (S:Set _))))] at R
  dsimp only
  rw [eq,←R,←U,Finset.mul_sum,Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro x hx <;> rw [measureReal_restrict_apply (mF (measurableSet_singleton x))]
  · exact (block n x).1
  · exact (block n x).2

private theorem ray_shift (t : ℤ) (n : ℕ) : ray t ∘ shift^[n] = ray (t+n) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ',←Function.comp_assoc]
    have e : ray t ∘ shift=ray (t+1) := by funext x k;change x ((t+k)+1)=x ((t+1)+k);congr 1;omega
    rw [e,ih];congr 1;omega

private theorem ray_period (μ : Measure Path) {p : ℕ} (st : MeasurePreserving shift^[p] μ μ)
    (z : ℤ) : μ.map (ray ((p:ℤ)*z)) = μ.map (ray 0) := by
  have step (t : ℤ) (n : ℕ) : μ.map (ray (t+(p*n:ℕ)))=μ.map (ray t) := by
    rw [←ray_shift,←Measure.map_map (continuous_ray _).measurable (continuous_shift.measurable.iterate _)]
    have per := (st.iterate n).map_eq
    rw [←Function.iterate_mul] at per
    rw [per]
  cases z with
  | ofNat k => simpa using step 0 k
  | negSucc k =>
    have e := step ((p:ℤ)*Int.negSucc k) (k+1)
    have zero : (p:ℤ)*Int.negSucc k+(p*(k+1):ℕ)=0 := by push_cast;rw [Int.negSucc_eq];ring
    exact (zero ▸ e).symm

private def back {n : ℕ} (a : Raw n) := List.ofFn (fun j => a j.rev)
private theorem back_atom (s : ℤ) {n : ℕ} (a : Raw n) :
    (front n ∘ past s) ⁻¹' {a}=word (s-n) (back a) := by
  rw [back,word_ofFn];ext x
  change (fun j : Fin n => x (s-1-j.val))=a ↔ (fun j : Fin n => x (s-n+j.val))=(fun j => a j.rev)
  constructor
  · intro h;funext j;have e:=congrFun h j.rev;change x (s-1-(j.rev.val:ℤ))=_ at e
    simpa only [show s-1-(j.rev.val:ℤ)=s-n+j.val by rw [Fin.val_rev];omega] using e
  · intro h;funext j;have e:=congrFun h j.rev;change x (s-n+(j.rev.val:ℤ))=a j.rev.rev at e
    simpa only [show s-n+(j.rev.val:ℤ)=s-1-j.val by rw [Fin.val_rev];omega,Fin.rev_rev] using e

/-- The gap consists of `j` whole p-blocks, and both events may use an
entire semi-infinite ray. The cut may be at any integer block boundary. -/
theorem full {μ : Measure Path} [IsProbabilityMeasure μ] {p : ℕ} (hp : 0<p)
    (st : MeasurePreserving shift^[p] μ μ) {K ρ : ℝ}
    (blocks : ∀ j (u v : Words p), let ξ := μ.map (ray 0)
      |separated ξ j u v-weight ξ u*weight ξ v| ≤ K*ρ^j*weight ξ u*weight ξ v) :
    ∀ (z : ℤ) (j : ℕ) (A B : Set Path), MeasurableSet[observed (past ((p:ℤ)*z))] A →
      MeasurableSet[observed (ray ((p:ℤ)*z+(p*j:ℕ)))] B →
      |μ.real (A∩B)-μ.real A*μ.real B| ≤ K*ρ^j*μ.real A*μ.real B := by
  intro z j A B hA hB
  let t := (p:ℤ)*z
  let b := t+(p*j:ℕ)
  let l := 1-K*ρ^j
  let r := 1+K*ρ^j
  let ξ := μ.map (ray 0)
  let : IsProbabilityMeasure ξ := Measure.isProbabilityMeasure_map (continuous_ray _).measurable.aemeasurable
  have two (n m : ℕ) (a : Raw (p*n)) (v : Raw (p*m)) :
      let U := (front (p*n) ∘ past t) ⁻¹' {a};let V := (front (p*m) ∘ ray b) ⁻¹' {v}
      l*μ.real U*μ.real V≤μ.real (U∩V) ∧ μ.real (U∩V)≤r*μ.real U*μ.real V := by
    let u : Words p := ⟨back a,by simp [back]⟩
    let v' : Words p := ⟨List.ofFn v,by simp⟩
    let start := t-(p*n:ℕ)
    have r0 : μ.map (ray start)=ξ := by simpa [start,t,mul_sub] using ray_period μ st (z-n)
    have r1 : μ.map (ray b)=ξ := by simpa [b,t,mul_add] using ray_period μ st (z+j)
    have ul : u.val.length=p*n := by simp [u,back]
    have e : PathLaw.shift^[u.val.length+p*j] ∘ ray start = ray b := by
      funext x k;rw [Function.comp_apply,shift_iterate_apply];change x (start+((↑(u.val.length+p*j+k):ℤ))) = x (b+k)
      rw [ul];dsimp [start,b];push_cast;congr 1;ring
    have U : μ.real (word start u.val)=weight ξ u := by
      rw [weight,←r0];exact (map_measureReal_apply (continuous_ray _).measurable (measurable_wordAtom _)).symm
    have V : μ.real (word b v'.val)=weight ξ v' := by
      rw [weight,←r1];exact (map_measureReal_apply (continuous_ray _).measurable (measurable_wordAtom _)).symm
    have J : μ.real (word start u.val ∩ word b v'.val)=separated ξ j u v' := by
      rw [separated_eq,←r0,map_measureReal_apply (continuous_ray _).measurable
        ((measurable_wordAtom _).inter ((PathLaw.measurable_shift.iterate _) (measurable_wordAtom _)))]
      rw [Set.preimage_inter,←Set.preimage_comp,e];rfl
    dsimp only
    rw [back_atom,show (front (p*m) ∘ ray b) ⁻¹' {v}=word b v'.val from (word_ofFn b v).symm]
    change l*μ.real (word start u.val)*μ.real (word b v'.val) ≤ _ ∧ _ ≤ r*μ.real (word start u.val)*μ.real (word b v'.val)
    rw [U,V,J]
    have tbl:=abs_le.mp (blocks j u v')
    dsimp only [l,r,ξ] at *
    constructor <;> nlinarith [tbl.1,tbl.2]
  have ml := measurable_past t
  have mr := (continuous_ray b).measurable
  have left (m : ℕ) (v : Raw (p*m)) : let V := (front (p*m) ∘ ray b) ⁻¹' {v}
      (l*μ.real V)*μ.real A≤μ.real (A∩V) ∧ μ.real (A∩V)≤(r*μ.real V)*μ.real A := by
    apply extend_multiple μ (past t) ml hp ((front (p*m) ∘ ray b) ⁻¹' {v}) ((measurable_pi_lambda _ (fun i : Fin (p*m) => measurable_pi_apply i.val)).comp mr (measurableSet_singleton v)) _ _ _ A hA
    intro n a;simpa only [mul_right_comm] using two n m a v
  have ev:=extend_multiple μ (ray b) mr hp A (ml.comap_le _ hA) (l*μ.real A) (r*μ.real A) (fun m v => by
    simpa only [inter_comm, mul_right_comm] using left m v) B hB
  rw [inter_comm B A] at ev
  dsimp only [l,r] at ev
  exact abs_le.mpr ⟨by linarith [ev.1],by linarith [ev.2]⟩

end
end BDC.ExponentialEvents
