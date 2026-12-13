import BDC.CyclicContrast

/-! ISIT §IV. Each admissible cylinder contains a periodic point of the support,
including on the aligned block alphabet of a fixed cyclic phase. -/
namespace BDC.PeriodicDensity
open BDC.Periodic BDC.Cylinders BDC.PeriodicRow BDC.PeriodicScore BDC.Contrast
open BDC.Information (Raw)
open BDC.Source BDC.CyclicGeometry BDC.CyclicContrast
noncomputable section

/-- Fixed gaps give an admissible periodic repetition starting in any specified
nonempty cylinder. The auxiliary alphabet consists of all fixed-length bridges. -/
theorem specified_period {α : Type} [Fintype α] (L : List α → Prop)
    (factor : ∀ l w r, L (l++w++r) → L w) (g : ℕ)
    (join : ∀ u v, L u → L v → ∃ z : Fin g → α, L (u++List.ofFn z++v))
    (w : List α) (pos : L w) :
    ∃ r : List α, ∀ n, L (wordPower (w++r) n) := by
  classical
  let encode (s : List (Fin g → α)) := s.flatMap fun z => w ++ List.ofFn z
  let admissible (s : List (Fin g → α)) := L (encode s ++ w)
  have append (a b) : encode (a++b)=encode a++encode b := List.flatMap_append
  have one (z : Fin g → α) : encode [z] = w++List.ofFn z := by simp [encode]
  have factorial (a b c) (ok : admissible (a++b++c)) : admissible b := by
    cases c with
    | nil =>
      apply factor (encode a) (encode b ++ w) []
      simpa [admissible,append,List.append_assoc] using ok
    | cons z zs =>
      apply factor (encode a) (encode b ++ w) (List.ofFn z ++ encode zs ++ w)
      simpa [admissible,append,encode,List.flatMap_append,List.append_assoc] using ok
  obtain ⟨z,hz⟩ := join w w pos pos
  have seed : admissible [z] := by simpa [admissible,one] using hz
  have connector (a b) (_ : a≠[]) (_ : b≠[]) (ha : admissible a) (hb : admissible b) :
      ∃ c : List (Fin g → α), c.length=1 ∧ admissible (a++c++b) := by
    obtain ⟨t,ht⟩ := join (encode a ++ w) (encode b ++ w) ha hb
    exact ⟨[t],rfl,by simpa [admissible,encode,List.flatMap_append,List.append_assoc] using ht⟩
  obtain ⟨p,hp,pow⟩ := periodic_of_fixed_gap Finset.univ.toList (by simp) admissible factorial
    ⟨[z],by simp,seed⟩ 1 connector
  obtain ⟨a,bs,rfl⟩ := List.exists_cons_of_ne_nil hp
  let r := List.ofFn a ++ encode bs
  have id : encode (a::bs)=w++r := by simp [r,encode,List.append_assoc]
  have powers (n : ℕ) : encode (wordPower (a::bs) n) = wordPower (w++r) n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [wordPower,append,id,ih]
  exact ⟨r,fun n => factor [] _ w (by simpa [admissible,powers] using pow n)⟩

private theorem prefix_raw {w r : Word} (hn : w++r≠[]) :
    raw (ofPeriod (w++r) hn) 0 w.length=w := by
  have h := raw_period_word (w++r) hn 1
  simp only [one_mul,wordPower,List.nil_append,List.length_append,raw_append] at h
  have := congrArg (List.take w.length) h
  simpa [List.take_append,raw_len] using this

private theorem raw_supported (P : Family) (hp : Stationary P) (V : Orbit)
    (rep : ∀ k, 0<mass P (raw V 0 (k*V.h))) (s n : ℕ) :
    0<mass P (raw V s n) := by
  have len : s+n≤(s+n)*V.h := Nat.le_mul_of_pos_right _ V.hpos
  have pos := rep (s+n)
  rw [←Nat.add_sub_of_le len,raw_append,raw_append V 0 s n,Nat.zero_add] at pos
  exact (pos.trans_le (prefix_mass_le P hp _ _)).trans_le (suffix_mass_le P hp _ _)

/-- Every supported nonempty word in a source satisfying fixed-gap lower
comparison begins a periodic orbit. All subwords of that orbit are supported. -/
theorem ordinary (P : Family) (hp : Stationary P) (g : ℕ) {c C : ℝ} (hc : 0<c)
    (h : ProductBounds P g c C) (w : Word) (hw : w≠[]) (pos : 0<mass P w) :
    ∃ V : Orbit, raw V 0 w.length=w ∧ ∀ s n, 0<mass P (raw V s n) := by
  have join (u v) (hu : 0<mass P u) (hv : 0<mass P v) :
      ∃ z : Fin g → Bool, 0<mass P (u++List.ofFn z++v) := by
    have H := (mul_pos (mul_pos hc hu) hv).trans_le (h g le_rfl u v).1
    obtain ⟨z,_,hz⟩ := (Finset.sum_pos_iff_of_nonneg (fun z (_ : z∈Finset.univ) =>
      (P (u++List.ofFn z++v)).property.1)).mp H
    exact ⟨z,hz⟩
  obtain ⟨r,pow⟩ := specified_period (fun v => 0<mass P v)
    (fun l v t h => (h.trans_le (prefix_mass_le P hp _ _)).trans_le (suffix_mass_le P hp _ _))
    g join w pos
  have hn : w++r≠[] := by simp [hw]
  exact ⟨ofPeriod (w++r) hn,prefix_raw hn,raw_supported P hp _ (fun j => by
    change 0<mass P (raw (ofPeriod (w++r) hn) 0 (j*(w++r).length))
    rw [raw_period_word];exact pow j)⟩

/-- For an individual cyclic phase the period is a multiple of the number of
phases. Every word at a block-aligned offset remains in that phase's support. -/
theorem phase {P : Family} (S : System P) (i : Fin S.h) (w : Word) (hw : w≠[])
    (pos : 0<mass (S.phases i) w) :
    ∃ V : Orbit, S.h∣V.h ∧ raw V 0 w.length=w ∧
      ∀ s n, S.h∣s → 0<mass (S.phases i) (raw V s n) := by
  classical
  let L (a : List (Raw S.h)) := 0<mass (S.phases i) (expand a)
  have div (a : List (Raw S.h)) : S.h∣(expand a).length := by rw [expand_len];exact dvd_mul_right ..
  have fac (l a r) (ha : L (l++a++r)) : L a :=
    CyclicContrast.factor S i (expand l) (expand a) (expand r) (div l) (by simpa [L,expand] using ha)
  obtain ⟨b,hb⟩ := S.divisible
  have join (u v) (hu : L u) (hv : L v) :
      ∃ z : Fin b → Raw S.h, L (u++List.ofFn z++v) := by
    have H := (mul_pos (mul_pos S.lower_pos hu) hv).trans_le
      (S.aligned i S.G le_rfl S.divisible (expand u) (expand v) (div u) (div v)).1
    obtain ⟨z,_,hz⟩ := (Finset.sum_pos_iff_of_nonneg (fun z (_ : z∈Finset.univ) =>
      (S.phases i (expand u++List.ofFn z++expand v)).property.1)).mp H
    obtain ⟨c,hc,ec⟩ := blocks_of (p:=S.h) b (List.ofFn z) (by rw [List.length_ofFn,hb])
    let t : Fin b → Raw S.h := fun j => c[j.val]'(hc ▸ j.isLt)
    have ht : List.ofFn t=c := by apply List.ext_getElem <;> simp [hc,t]
    change 0<mass (S.phases i) (expand u++List.ofFn z++expand v) at hz
    exact ⟨t,by simpa [L,ht,expand,← ec] using hz⟩
  obtain ⟨k,_,hd⟩ := S.pad w.length
  have sum := Sliding.suffix_total _ (S.consistent i) k w
  obtain ⟨z,_,hz⟩ := (Finset.sum_pos_iff_of_nonneg (fun z (_ : z∈Finset.univ) =>
    (S.phases i (w++List.ofFn z)).property.1)).mp (pos.trans_eq sum.symm)
  obtain ⟨q,hq⟩ := hd
  obtain ⟨a,_,ea⟩ := blocks_of (p:=S.h) q (w++List.ofFn z) (by simpa using hq)
  change 0<mass (S.phases i) (w++List.ofFn z) at hz
  have hs : L a := by simpa [L,ea] using hz
  obtain ⟨r,rep⟩ := specified_period L fac b join a hs
  let v := expand (a++r)
  have ev : v = w++(List.ofFn z++expand r) := by
    change expand (a++r)=_;rw [show expand (a++r)=expand a++expand r from List.flatMap_append,ea,List.append_assoc]
  have vn : v≠[] := by simp [ev,hw]
  have Vpow (j : ℕ) : 0<mass (S.phases i) (raw (ofPeriod v vn) 0 (j*v.length)) := by
    rw [raw_period_word]
    have eq : expand (wordPower (a++r) j)=wordPower v j := by
      induction j with
      | zero => rfl
      | succ j ih => exact List.flatMap_append.trans (congrArg (·++v) ih)
    have := rep j
    simpa [L,eq] using this
  refine ⟨ofPeriod v vn,div _,?_,fun s n ds => ?_⟩
  · have hh : w++(List.ofFn z++expand r)≠[] := ev ▸ vn
    simpa [ev] using prefix_raw hh
  · let V := ofPeriod v vn
    have len : s+n≤(s+n)*V.h := Nat.le_mul_of_pos_right _ V.hpos
    have h := Vpow (s+n)
    change 0<mass (S.phases i) (raw V 0 ((s+n)*V.h)) at h
    rw [←Nat.add_sub_of_le len,raw_append,raw_append V 0 s n,Nat.zero_add] at h
    exact CyclicContrast.factor S i _ _ _ (by simpa [raw_len] using ds) h

end
end BDC.PeriodicDensity
