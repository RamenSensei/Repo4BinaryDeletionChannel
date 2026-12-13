import BDC.ExteriorSigma
import BDC.ExteriorAtoms

/-! Full past/future sigma-algebras and conditioning on both exteriors of a
buffered raw word on the integer lattice. -/
namespace BDC.Exterior
open BDC.Cylinders BDC.Information BDC.Source BDC.TwoSided BDC.ExteriorAtoms BDC.ExteriorSigma MeasureTheory Set
noncomputable section

/-- All sites strictly before the cut, read outwards. -/
def past (s : ℤ) (x : Path) (j : ℕ) := x (s-1-j)
/-- Simultaneous observation of the two infinite exterior rays. -/
def outside (s t : ℤ) (x : Path) (j : ℕ) := (past s x j,ray t x j)

theorem measurable_past (s : ℤ) : Measurable (past s) := measurable_pi_lambda _ (fun j => measurable_pi_apply _)
theorem measurable_outside (s t : ℤ) : Measurable (outside s t) := measurable_pi_lambda _ (fun j =>
  (measurable_pi_apply _).prodMk (measurable_pi_apply _))

abbrev observed {D : Type*} [MeasurableSpace D] (f : Path→ℕ→D) := (inferInstance : MeasurableSpace (ℕ→D)).comap f

def EventBounds (μ : Measure Path) (g : ℕ) (c C : ℝ) : Prop :=
  ∀ s : ℤ, ∀ j : ℕ, g ≤ j → ∀ A B : Set Path, MeasurableSet[observed (past s)] A →
    MeasurableSet[observed (ray (s+j))] B →
    c*μ.real A*μ.real B ≤ μ.real (A ∩ B) ∧ μ.real (A ∩ B) ≤ C*μ.real A*μ.real B

def PsiMixing (μ : Measure Path) : Prop := ∀ ε : ℝ, 0<ε → ∃ g, EventBounds μ g (1-ε) (1+ε)

private def backwards {n : ℕ} (a : Raw n) : Word := List.ofFn (fun j => a j.rev)

private theorem past_atom (s : ℤ) {n : ℕ} (a : Raw n) :
    (front n ∘ past s) ⁻¹' {a} = word (s-n) (backwards a) := by
  rw [backwards,word_ofFn]
  ext x
  change (fun j : Fin n => x (s-1-j.val))=a ↔ (fun j : Fin n => x (s-n+j.val))=(fun j => a j.rev)
  constructor
  · intro h;funext j
    have e := congrFun h j.rev
    change x (s-1-(j.rev.val:ℤ))=_ at e
    simpa only [show s-1-(j.rev.val:ℤ)=s-n+j.val by rw [Fin.val_rev];omega] using e
  · intro h;funext j
    have e := congrFun h j.rev
    change x (s-(n:ℤ)+j.rev.val)=a j.rev.rev at e
    simpa only [show s-(n:ℤ)+j.rev.val=s-1-j.val by rw [Fin.val_rev];omega,Fin.rev_rev] using e

private theorem future_atom (t : ℤ) {n : ℕ} (a : Raw n) :
    (front n ∘ ray t) ⁻¹' {a} = word t (List.ofFn a) := (word_ofFn ..).symm

theorem outside_atom (s t : ℤ) {n : ℕ} (a : Fin n → Bool × Bool) :
    (front n ∘ outside s t) ⁻¹' {a} =
      word (s-n) (backwards (fun j => (a j).1)) ∩ word t (List.ofFn (fun j => (a j).2)) := by
  rw [←past_atom,←future_atom]
  ext x
  change (fun j : Fin n => (past s x j.val, ray t x j.val))=a ↔
    (fun j : Fin n => past s x j.val)=(fun j => (a j).1) ∧ (fun j : Fin n => ray t x j.val)=(fun j => (a j).2)
  exact ⟨fun h => ⟨funext (fun j => congrArg Prod.fst (congrFun h j)),funext (fun j => congrArg Prod.snd (congrFun h j))⟩,
    fun ⟨h,k⟩ => funext (fun j => Prod.ext (congrFun h j) (congrFun k j))⟩

theorem past_meas_word (s : ℤ) (u : Word) : MeasurableSet[observed (past s)] (word (s-u.length) u) := by
  let a (j : Fin u.length) := u.get j.rev
  have e : backwards a=u := by simp only [backwards,a,Fin.rev_rev,List.ofFn_get]
  rw [←show (front u.length ∘ past s) ⁻¹' {a}=word (s-u.length) u by rw [past_atom,e]]
  exact ⟨front u.length ⁻¹' {a},(measurable_pi_lambda _ (fun j : Fin u.length => measurable_pi_apply j.val)) (measurableSet_singleton a),rfl⟩

theorem future_meas_word (s : ℤ) (v : Word) : MeasurableSet[observed (ray s)] (word s v) :=
  ⟨_,BDC.InvariantRank.measurable_wordAtom v,rfl⟩

/-- Atom-to-event extension for a law that may vary with the raw origin. -/
theorem event_of_atoms (μ : Measure Path) [IsProbabilityMeasure μ] (g : ℕ) (c C : ℝ)
    (atomic : ∀ s j, g ≤ j → ∀ u v : Word,
      let U := word s u; let V := word (s+u.length+j) v
      c*μ.real U*μ.real V ≤ μ.real (U∩V) ∧ μ.real (U∩V) ≤ C*μ.real U*μ.real V) :
    EventBounds μ g c C := by
    intro s j hj A B hA hB
    let l := past s
    let r := ray (s+j)
    have ml := measurable_past s
    have mr := (continuous_ray (s+j)).measurable
    have between (n m : ℕ) (a : Raw n) (b : Raw m) :
        let U := (front n ∘ l) ⁻¹' {a}; let V := (front m ∘ r) ⁻¹' {b}
        c*μ.real U*μ.real V ≤ μ.real (U∩V) ∧ μ.real (U∩V) ≤ C*μ.real U*μ.real V := by
      dsimp only [l,r]
      rw [past_atom,future_atom]
      have e := atomic (s-n) j hj (backwards a) (List.ofFn b)
      simpa only [backwards,List.length_ofFn,sub_add_cancel] using e
    have left (m : ℕ) (b : Raw m) :
        let V := (front m ∘ r) ⁻¹' {b}
        (c*μ.real V)*μ.real A ≤ μ.real (A ∩ V) ∧ μ.real (A ∩ V) ≤ (C*μ.real V)*μ.real A := by
      apply extend μ l ml ((front m ∘ r) ⁻¹' {b}) ((measurable_pi_lambda _ (fun i : Fin m => (measurable_pi_apply i.val).comp mr)) (measurableSet_singleton b)) _ _ _ A hA
      intro n a
      simpa only [mul_right_comm] using between n m a b
    have e := extend μ r mr A (ml.comap_le _ hA) (c*μ.real A) (C*μ.real A) (fun m b => by
      simpa only [inter_comm, mul_right_comm] using left m b) B hB
    simpa only [inter_comm B A] using e

variable (μ : Measure Path) [IsProbabilityMeasure μ] (P : Family)
variable (mat : ∀ s n (a : Raw n), μ.real (TwoSided.atom s a)=marginal P n a)

include mat in
/-- The finite word comparison is equivalent to the uniform comparison for
arbitrary events in the entire separated past and future sigma-algebras. -/
theorem product_iff (g : ℕ) (c C : ℝ) : ProductBounds P g c C ↔ EventBounds μ g c C := by
  constructor
  · intro h
    apply event_of_atoms
    intro s j hj u v
    simpa only [pair μ P mat,single μ P mat] using h j hj u v
  · intro h j hj u v
    have lb := past_meas_word (u.length:ℤ) u
    rw [sub_self] at lb
    have e := h (u.length:ℤ) j hj _ _ lb (future_meas_word _ v)
    have t := pair μ P mat 0 j u v
    simp only [zero_add] at t
    simpa only [t,single μ P mat] using e

include mat in
theorem psi_iff : Source.PsiMixing P ↔ PsiMixing μ := by
  apply forall_congr' ;intro ε;apply forall_congr';intro _
  exact exists_congr fun g => product_iff μ P mat g _ _

include mat in
/-- A core can be conditioned on the joint sigma-algebra of *both* infinite
raw exteriors with the same constants as for each finite rectangular atom. -/
theorem core_event {g i j : ℕ} {c C : ℝ} (hc : 0<c) (hC : 0<C) (h : ProductBounds P g c C)
    (hi : g ≤ i) (hj : g ≤ j) (s : ℤ) (w : Word) (E : Set Path)
    (hE : MeasurableSet[observed (outside s (s+i+w.length+j))] E) :
    (c^2/C*mass P w)*μ.real E ≤ μ.real (E ∩ word (s+i) w) ∧
    μ.real (E ∩ word (s+i) w) ≤ (C^2/c*mass P w)*μ.real E := by
  apply extend μ _ (measurable_outside ..) _ (measurable_word _ _) _ _ _ E hE
  intro n a
  dsimp only
  rw [outside_atom]
  let u := backwards (fun j => (a j).1)
  let v := List.ofFn (fun j => (a j).2)
  have fix : s-n+(u.length:ℤ)=s := by simp [u,backwards]
  have e := pair μ P mat (s-n) (i+w.length+j) u v
  have t := three μ P mat (s-n) i j u w v
  rw [fix] at e t
  simp only [Nat.cast_add,←add_assoc] at e
  change _*μ.real (word (s-n) u ∩ word _ v) ≤ _ ∧ _ ≤ _*μ.real (word (s-n) u ∩ word _ v)
  rw [inter_right_comm (word (s-n) u) (word _ v),t,e]
  have ex := h (i+w.length+j) (by omega) u v
  have b := triple_bounds hc hC h hi hj u w v
  have low : 0 ≤ c^2/C*mass P w := mul_nonneg (div_nonneg (sq_nonneg c) hC.le) (P w).property.1
  have high : 0 ≤ C^2/c*mass P w := mul_nonneg (div_nonneg (sq_nonneg C) hc.le) (P w).property.1
  constructor
  · calc
      _ ≤ _ := mul_le_mul_of_nonneg_left ex.2 low
      _ = c^2 * mass P u * mass P w * mass P v := by field_simp
      _ ≤ _ := b.1
  · calc
      _ ≤ _ := b.2
      _ = (C^2/c*mass P w)*(c*mass P u*mass P v) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ex.1 high

end
end BDC.Exterior
