import BDC.PathResults

/-! Sliding cylinder tests between two exterior words, with all weights
constructed from a stationary probability measure on integer-indexed paths. -/
namespace BDC.BufferedWindows
open BDC.Cylinders BDC.Source BDC.Information BDC.TwoSided BDC.Exterior BDC.ExteriorAtoms
open MeasureTheory Set Finset

noncomputable section

def matchesWord {m : ℕ} (z : Raw m) (t : ℕ) (a : Word) : Prop :=
  ((List.ofFn z).drop t).take a.length = a

instance {m : ℕ} (z : Raw m) (t : ℕ) (a : Word) : Decidable (matchesWord z t a) :=
  inferInstanceAs (Decidable (((List.ofFn z).drop t).take a.length = a))

structure Bounds (P : Family) (g k L j : ℕ) (c C : ℝ) (u v a b : Word) where
  A : Raw (L+(a.length+k+b.length)) → ℝ
  D : Raw (L+(a.length+k+b.length)) → ℝ
  J : Raw (L+(a.length+k+b.length)) → ℝ
  nonnegA : ∀ z, 0 ≤ A z
  nonnegD : ∀ z, 0 ≤ D z
  nonnegJ : ∀ z, 0 ≤ J z
  sumA : ∑ z,A z=mass P u
  sumD : ∑ z,D z=mass P v
  sumJ : ∑ z,J z=joint P j u v
  upperA : ∀ z, A z ≤ C * mass P u * marginal P _ z
  upperD : ∀ z, D z ≤ C * mass P v * marginal P _ z
  upperJ : ∀ z, J z ≤ C^2 * mass P u * mass P v * marginal P _ z
  compare : ∀ t : Fin L,
    let left := ∑ z, if matchesWord z t.val a then A z else 0
    let right := ∑ z, if matchesWord z (t.val+a.length+k) b then D z else 0
    let both := ∑ z, if matchesWord z t.val a ∧ matchesWord z (t.val+a.length+k) b then J z else 0
    c*left*right ≤ both ∧ both ≤ C*left*right

theorem mem_word_iff (s : ℤ) (w : Word) (x : Path) :
    x ∈ word s w ↔ ∀ i : Fin w.length, x (s+i.val)=w.get i := by
  constructor
  · intro h i; exact h i i.isLt
  · intro h i hi; exact h ⟨i,hi⟩

private theorem tested (s : Fin n → ℕ) (a : Fin n → Bool) :
    MeasurableSet {y : ℕ → Bool | ∀ i, y (s i) = a i} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_pi_apply _) measurable_const

theorem past_word {s t : ℤ} (w : Word) (h : s+w.length ≤ t) :
    MeasurableSet[observed (past t)] (word s w) := by
  let f (i : Fin w.length) := (t-1-(s+i.val)).toNat
  refine ⟨_,tested f w.get,?_⟩
  ext x
  rw [mem_word_iff]
  change (∀ i, x (t-1-(f i:ℤ))=w.get i) ↔ _
  have e (i : Fin w.length) : t-1-(f i:ℤ)=s+i.val := by
    dsimp [f]; rw [Int.toNat_of_nonneg (by have := i.isLt;omega)];ring
  simp only [e]

theorem future_word {s t : ℤ} (w : Word) (h : t ≤ s) :
    MeasurableSet[observed (ray t)] (word s w) := by
  let f (i : Fin w.length) := (s+i.val-t).toNat
  refine ⟨_,tested f w.get,?_⟩
  ext x
  rw [mem_word_iff]
  change (∀ i, x (t+(f i:ℤ))=w.get i) ↔ _
  have e (i : Fin w.length) : t+(f i:ℤ)=s+i.val := by
    dsimp [f];rw [Int.toNat_of_nonneg (by omega)];ring
  simp only [e]

theorem matches_iff {m t : ℕ} {a : Word} {z : Raw m} {x : Path} (bound : t+a.length≤m)
    (hz : x ∈ TwoSided.atom 0 z) : matchesWord z t a ↔ x ∈ word t a := by
  have coord (i : ℕ) (hi : i<m) : x (i:ℤ)=z ⟨i,hi⟩ := by
    simpa [PathLaw.initial,TwoSided.ray] using congrFun hz ⟨i,hi⟩
  let s := ((List.ofFn z).drop t).take a.length
  have len : s.length = a.length := by simp [s,List.length_drop,List.length_take];omega
  have bit (i : ℕ) (hi : i<s.length) : s[i] = x ((t:ℤ)+i) := by
    have ib : i < a.length := len ▸ hi
    have il : t+i<m := by omega
    simpa [s,List.getElem_take,List.getElem_drop,List.getElem_ofFn,Nat.cast_add] using (coord (t+i) il).symm
  rw [mem_word_iff]
  change s=a ↔ _
  constructor
  · intro e i
    have h := bit i.val (len.symm ▸ i.isLt)
    rw [←h]
    exact List.getElem_of_eq e (i:=i.val) (by rw [len];exact i.isLt)
  · intro h
    apply List.ext_getElem len
    intro i hi hj
    exact (bit i hi).trans (h ⟨i,hj⟩)

/-- Test the same raw coordinates via a shorter window starting at t. -/
theorem matches_window {w L : ℕ} (t : Fin L) (z : Raw (L+w)) (j : ℕ) (a : Word)
    (room : j+a.length≤w) :
    matchesWord (fun i : Fin w => z ⟨t.val+i.val,by omega⟩) j a ↔ matchesWord z (t.val+j) a := by
  unfold matchesWord
  apply Iff.of_eq
  apply congrArg (fun l : Word => l = a)
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn]
    omega
  · intro l h₁ h₂
    simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn]
    congr 1;apply Fin.ext;dsimp;omega

private theorem partition (μ : Measure Path) [IsProbabilityMeasure μ] (m : ℕ) (E : Set Path)
    (hE : MeasurableSet E) : ∑ z : Raw m, μ.real (E ∩ TwoSided.atom 0 z)=μ.real E := by
  let f (z : Raw m) := E ∩ TwoSided.atom 0 z
  have dis : Pairwise fun i j => Disjoint (f i) (f j) := by
    intro i j h;rw [Set.disjoint_left];exact fun _ hi hj => h (hi.2.symm.trans hj.2)
  have tot : (⋃ z, f z)=E := by
    ext x;exact ⟨fun h => (mem_iUnion.mp h).elim fun _ v => v.1,
      fun h => mem_iUnion.mpr ⟨PathLaw.initial m (ray 0 x),h,rfl⟩⟩
  rw [←tot]
  simpa only [Finset.mem_univ,Set.iUnion_true,tot] using
    (measureReal_biUnion_finset (μ:=μ) (s:=Finset.univ) (f:=f)
      (fun a _ b _ hab => dis hab) (fun z _ => hE.inter (clopen_atom _ z).isOpen.measurableSet)).symm

private theorem selected (μ : Measure Path) [IsProbabilityMeasure μ] (m : ℕ) (E T : Set Path)
    (hE : MeasurableSet E) (hT : MeasurableSet T) (p : Raw m → Prop) [DecidablePred p]
    (hp : ∀ z x, x ∈ TwoSided.atom 0 z → (p z ↔ x ∈ T)) :
    (∑ z,if p z then μ.real (E∩TwoSided.atom 0 z) else 0)=μ.real (E∩T) := by
  rw [←partition μ m (E∩T) (hE.inter hT)]
  apply sum_congr rfl
  intro z _
  by_cases h : p z
  · rw [if_pos h]
    congr 1;ext x
    exact ⟨fun ⟨he,hz⟩ => ⟨⟨he,(hp z x hz).mp h⟩,hz⟩,fun ⟨⟨he,_⟩,hz⟩ => ⟨he,hz⟩⟩
  · rw [if_neg h]
    have em : (E∩T)∩TwoSided.atom 0 z=∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun x hx => h ((hp z x hx.2).mpr hx.1.2)
    simp [em]

theorem fixed_window (μ : ProbabilityMeasure Path) (pres : MeasurePreserving shift μ μ)
    (k : ℕ) (a b : Word) :
    let w := a.length+k+b.length
    let p := marginal (PathResults.law μ) w
    (∑ z,if matchesWord z 0 a then p z else 0)=mass (PathResults.law μ) a ∧
    (∑ z,if matchesWord z (a.length+k) b then p z else 0)=mass (PathResults.law μ) b ∧
    (∑ z,if matchesWord z 0 a ∧ matchesWord z (a.length+k) b then p z else 0)=joint (PathResults.law μ) k a b := by
  let w := a.length+k+b.length
  let W := word 0 a
  let V := word ((a.length+k:ℕ):ℤ) b
  have hw := measurable_word 0 a
  have hv := measurable_word ((a.length+k:ℕ):ℤ) b
  have i₁ (z : Raw w) (x : Path) (hz : x ∈ TwoSided.atom 0 z) : matchesWord z 0 a ↔ x ∈ W :=
    matches_iff (by dsimp [w];omega) hz
  have i₂ (z : Raw w) (x : Path) (hz : x ∈ TwoSided.atom 0 z) : matchesWord z (a.length+k) b ↔ x ∈ V :=
    matches_iff (by dsimp [w];omega) hz
  let ν : Measure Path := μ
  have mat := PathResults.all_marginals μ pres
  have s₁ := selected ν w univ W MeasurableSet.univ hw _ i₁
  have s₂ := selected ν w univ V MeasurableSet.univ hv _ i₂
  have sb := selected ν w univ (W∩V) MeasurableSet.univ (hw.inter hv) _
    (fun z x hz => (i₁ z x hz).and (i₂ z x hz))
  have p := pair ν _ mat 0 k a b
  simp only [zero_add,←Nat.cast_add] at p
  simp only [Set.univ_inter,ν,mat] at s₁ s₂ sb
  exact ⟨s₁.trans (single ν _ mat _ a),s₂.trans (single ν _ mat _ b),sb.trans p⟩

theorem measured_bounds (μ : ProbabilityMeasure Path) (pres : MeasurePreserving shift μ μ)
    {g k L j : ℕ} {c C : ℝ} (h : EventBounds μ g c C)
    (u v a b : Word) (hk : g ≤ k) (hj : g+(L+(a.length+k+b.length))+g ≤ j) :
    ∃ B : Bounds (PathResults.law μ) g k L j c C u v a b,
      let U := word (-(g:ℤ)-(u.length:ℤ)) u
      let V := word ((j:ℤ)-(g:ℤ)) v
      ∀ z, B.A z = (μ : Measure Path).real (U∩TwoSided.atom 0 z) ∧
        B.D z = (μ : Measure Path).real (TwoSided.atom 0 z∩V) ∧
        B.J z = (μ : Measure Path).real ((U∩V)∩TwoSided.atom 0 z) := by
  have hC : 0 ≤ C := by
    have e := (h 0 g le_rfl Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ).2
    have one : (1:ℝ) ≤ C := by simpa using e
    exact zero_le_one.trans one
  let ν : Measure Path := μ
  let P := PathResults.law μ
  let m := L+(a.length+k+b.length)
  let s := -(g:ℤ)-(u.length:ℤ)
  let r := (j:ℤ)-(g:ℤ)
  let U := word s u
  let V := word r v
  let Z (z : Raw m) := TwoSided.atom 0 z
  let A (z : Raw m) := ν.real (U∩Z z)
  let D (z : Raw m) := ν.real (V∩Z z)
  let J (z : Raw m) := ν.real ((U∩V)∩Z z)
  have mat := PathResults.all_marginals μ pres
  have muU : ν.real U=mass P u := single ν _ mat s u
  have muV : ν.real V=mass P v := single ν _ mat r v
  have muZ (z : Raw m) : ν.real (Z z)=marginal P m z := mat 0 m z
  have muJ : ν.real (U∩V)=joint P j u v := by
    have e : s+u.length+j=r := by dsimp [s,r];ring
    simpa only [e] using pair ν P mat s j u v
  have hU := measurable_word s u
  have hV := measurable_word r v
  have measZU (z : Raw m) : MeasurableSet[observed (ray (-(g:ℤ)+(g:ℤ)))] (Z z) := by
    dsimp only [Z];rw [←word_ofFn];apply future_word;omega
  have measZP (z : Raw m) : MeasurableSet[observed (past (m:ℤ))] (Z z) := by
    dsimp only [Z];rw [←word_ofFn];apply past_word;simp
  have beforeU {t : ℤ} (e : -(g:ℤ) ≤ t) : MeasurableSet[observed (past t)] U := by
    apply past_word;dsimp [s];omega
  have afterV {t : ℤ} (e : t ≤ r) : MeasurableSet[observed (ray t)] V := future_word v e
  have room : (m:ℤ)+g ≤ r := by dsimp [m,r];omega
  have upperA (z : Raw m) : A z ≤ C * mass P u * marginal P m z := by
    have q := (h (-(g:ℤ)) g le_rfl U (Z z) (beforeU le_rfl) (measZU z)).2
    change A z ≤ C * ν.real U * ν.real (Z z) at q
    simpa only [muU,muZ] using q
  have upperD (z : Raw m) : D z ≤ C * mass P v * marginal P m z := by
    have q := (h (m:ℤ) g le_rfl (Z z) V (measZP z) (afterV room)).2
    change ν.real (Z z ∩ V) ≤ C * ν.real (Z z) * ν.real V at q
    rw [Set.inter_comm,muV,muZ] at q
    exact q.trans_eq (by ring)
  have upperJ (z : Raw m) : J z ≤ C^2 * mass P u * mass P v * marginal P m z := by
    have q := (h (m:ℤ) g le_rfl (U∩Z z) V ((beforeU (by omega)).inter (measZP z)) (afterV room)).2
    change ν.real ((U∩Z z)∩V) ≤ C * A z * ν.real V at q
    rw [Set.inter_right_comm,muV] at q
    exact q.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (upperA z) hC) (show 0 ≤ mass P v from (P v).property.1)).trans_eq (by ring))
  refine ⟨⟨A,D,J,fun _ => measureReal_nonneg,fun _ => measureReal_nonneg,fun _ => measureReal_nonneg,
    (partition ν m U hU).trans muU,(partition ν m V hV).trans muV,(partition ν m (U∩V) (hU.inter hV)).trans muJ,
    upperA,upperD,upperJ,?_⟩,fun z => ⟨rfl,congrArg ν.real (Set.inter_comm V (Z z)),rfl⟩⟩
  intro t
  let pos := t.val+a.length+k
  let W := word (t.val:ℤ) a
  let Y := word (pos:ℤ) b
  have hW := measurable_word (t.val:ℤ) a
  have hY := measurable_word (pos:ℤ) b
  have e₁ (z : Raw m) (x : Path) (hz : x ∈ Z z) : matchesWord z t.val a ↔ x ∈ W :=
    matches_iff (by dsimp [m];omega) hz
  have e₂ (z : Raw m) (x : Path) (hz : x ∈ Z z) : matchesWord z pos b ↔ x ∈ Y :=
    matches_iff (by dsimp [m,pos];omega) hz
  have left := selected ν m U W hU hW _ e₁
  have right := selected ν m V Y hV hY _ e₂
  have both := selected ν m (U∩V) (W∩Y) (hU.inter hV) (hW.inter hY) _
    (fun z x hz => (e₁ z x hz).and (e₂ z x hz))
  have sep := h ((t.val:ℤ)+a.length) k hk (U∩W) (V∩Y)
    ((beforeU (by omega)).inter (past_word a le_rfl))
    ((afterV (by dsimp [r,m] at *;omega)).inter (future_word b (by dsimp [pos];omega)))
  have rearr : (U∩W)∩(V∩Y)=(U∩V)∩(W∩Y) := by ext x;simp only [mem_inter_iff];tauto
  rw [rearr] at sep
  dsimp only
  change c * ν.real (U∩W) * ν.real (V∩Y) ≤ ν.real ((U∩V)∩(W∩Y)) ∧ _ ≤ C * ν.real (U∩W) * ν.real (V∩Y) at sep
  rw [←left,←right,←both] at sep
  exact sep

theorem bounds (μ : ProbabilityMeasure Path) (pres : MeasurePreserving shift μ μ)
    {g k L j : ℕ} {c C : ℝ} (_hC : 0 ≤ C) (h : EventBounds μ g c C)
    (u v a b : Word) (hk : g ≤ k) (hj : g+(L+(a.length+k+b.length))+g ≤ j) :
    Nonempty (Bounds (PathResults.law μ) g k L j c C u v a b) :=
  (measured_bounds μ pres h u v a b hk hj).elim fun B _ => ⟨B⟩

end
end BDC.BufferedWindows
