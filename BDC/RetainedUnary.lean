import BDC.CyclicMean
import BDC.PhaseCore

/-! A stationary law missing one symbol is the Dirac law on a constant
sequence. Every actual phase has that same word law, including words with
zero mass. Conditioning and thinning therefore preserve its product law. -/
namespace BDC.RetainedUnary
open BDC.Cylinders BDC.Source BDC.CyclicGeometry BDC.Thinning
noncomputable section

private theorem forbidden (P : Family) (hP : Stationary P) (b : Bool) (z : mass P [b]=0)
    (w : Word) (mem : b∈w) : mass P w=0 := by
  obtain ⟨l,r,hr⟩ := List.append_of_mem mem
  subst w
  have cmp := (prefix_mass_le P hP (l++[b]) r).trans (suffix_mass_le P hP l [b])
  simpa only [List.append_assoc,List.singleton_append,z] using le_antisymm cmp (by rw [z];exact (P _).property.1)

private theorem unary_law (T : Family) (hn : mass T []=1)
    (cons : ∀ w, mass T w=mass T (w++[false])+mass T (w++[true]))
    (b : Bool) (ban : ∀ w, b∈w → mass T w=0) (w : Word) :
    mass T w = if b∈w then 0 else 1 := by
  induction w using List.reverseRecOn with
  | nil => simp [hn]
  | append_singleton w a ih =>
    by_cases h : b∈w++[a]
    · simp [h,ban _ h]
    · have h' : b∉w := fun k => h (List.mem_append_left _ k)
      have ne : a≠b := by rintro rfl;apply h;simp
      have hb := ban (w++[b]) (by simp)
      have e := cons w
      rw [ih,if_neg h'] at e
      rw [if_neg h]
      cases a <;> cases b <;> first | exact (ne rfl).elim | linarith only [e,hb]

theorem raw_unary {P : Family} (S : System P) (hP : Stationary P) {b : Bool} (z : mass P [b]=0) :
    (∀ w : Word, mass P w = if b∈w then 0 else 1) ∧
    ∀ i w, mass (S.phases i) w = if b∈w then 0 else 1 := by
  have ban := forbidden P hP b z
  refine ⟨unary_law P hP.1 hP.2.2 b ban,fun i => unary_law (S.phases i) (S.consistent i).1 (S.consistent i).2.2 b ?_⟩
  intro w mem
  have le := BDC.PhaseCore.atom_le S i w
  rw [ban w mem,mul_zero] at le
  exact le_antisymm le (S.nn i w)

theorem factor {P : Family} (S : System P) (hP : Stationary P) {b : Bool} (z : mass P [b]=0) :
    (∀ u v : Word, raw P (u++v) = raw P u*raw P v) ∧
    ∀ i u v, S.F i (u++v) = S.F i u*raw P v := by
  obtain ⟨main,ph⟩ := raw_unary S hP z
  constructor
  · intro u v
    by_cases hu : b∈u <;> by_cases hv : b∈v <;> simp [raw,main,hu,hv]
  · intro i u v
    by_cases hu : b∈u <;> by_cases hv : b∈v <;> simp [System.F,raw,main,ph,hu,hv]

theorem retained_factors {P : Family} (S : System P) (hP : Stationary P) {b : Bool}
    (z : mass P [b]=0) (d : ℝ) (u v : Word) :
    retained d P (u++v) = retained d P u * retained d P v := by
  let δ := ENNReal.ofReal d
  let F := raw P
  have f := (factor S hP z).1
  have one (a : Word) : read δ v (fun t => F (a++t)) = read δ v F * F a := by
    have e : (fun t => F (a++t))=(fun t=> F a*F t) := funext (f a)
    rw [e,read_smul,mul_comm]
  have e : read δ (u++v) F = read δ u F * read δ v F := by
    rw [read_append]
    simp_rw [one,read_smul]
    exact mul_comm _ _
  exact (congrArg ENNReal.toReal e).trans ENNReal.toReal_mul

end
end BDC.RetainedUnary
