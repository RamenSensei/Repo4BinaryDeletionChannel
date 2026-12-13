import BDC.Variational
import BDC.CoupledEdit
import BDC.Buffers

namespace BDC.RawGrid
open BDC.Channel BDC.Information BDC.Source BDC.Rate BDC.EditCost BDC.Thinning BDC.SupportEdit
open BDC.Cylinders (Stationary Family mass)
open scoped BigOperators
noncomputable section

def coreAt (a L m : ℕ) (x : Word) : Word := ((x.drop a).drop L).take m
def outside (a L m : ℕ) (x : Word) : Word × Word := (x.take a, (((x.drop a).drop L).drop m).drop L)

def event (P : Family) (n a L : ℕ) (J : Word) : Finset (Atom P n) :=
  Finset.univ.filter (fun x => coreAt a L J.length (List.ofFn x.val) = J)

def cell (P : Family) (n a L : ℕ) (J K : Word) : Cell (Atom P n) (Word × Word) where
  source := event P n a L J
  target := event P n a L K
  exterior := fun x => outside a L J.length (List.ofFn x.val)

private theorem sum_split (a b : ℕ) (F : Word → ℝ) :
    ∑ x : Raw (a+b), F (List.ofFn x) =
    ∑ u : Raw a, ∑ v : Raw b, F (List.ofFn u ++ List.ofFn v) := by
  rw [←(Fin.appendEquiv a b).sum_comp (fun x => F (List.ofFn x)),Fintype.sum_prod_type]
  simp [Fin.appendEquiv,List.ofFn_fin_append]

private theorem sum5 (a L m b : ℕ) (F : Word → ℝ) :
    ∑ x : Raw (a+(L+(m+(L+b)))), F (List.ofFn x) =
      ∑ u : Raw a, ∑ s : Raw L, ∑ j : Raw m, ∑ t : Raw L, ∑ v : Raw b,
        F (List.ofFn u ++ List.ofFn s ++ List.ofFn j ++ List.ofFn t ++ List.ofFn v) := by
  rw [sum_split]
  apply Finset.sum_congr rfl
  intro u _
  rw [sum_split _ _ (fun z => F (List.ofFn u ++ z))]
  apply Finset.sum_congr rfl
  intro s _
  rw [sum_split _ _ (fun z => F (List.ofFn u ++ (List.ofFn s ++ z)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [sum_split _ _ (fun z => F (List.ofFn u ++ (List.ofFn s ++ (List.ofFn j ++ z))))]
  simp only [List.append_assoc]

private theorem recover (u : Raw a) (s : Raw L) (j : Raw m) (t : Raw L) (v : Raw b) :
    let x := List.ofFn u ++ List.ofFn s ++ List.ofFn j ++ List.ofFn t ++ List.ofFn v
    (coreAt a L m x, outside a L m x) = (List.ofFn j, List.ofFn u, List.ofFn v) := by
  have take (n : ℕ) (x : Raw n) (y : Word) : (List.ofFn x ++ y).take n = List.ofFn x := by
    simpa only [List.length_ofFn] using List.take_left (l₁:=List.ofFn x) (l₂:=y)
  have drop (n : ℕ) (x : Raw n) (y : Word) : (List.ofFn x ++ y).drop n = y := by
    simpa only [List.length_ofFn] using List.drop_left (l₁:=List.ofFn x) (l₂:=y)
  simp only [coreAt,outside,List.append_assoc,take,drop]

/-- Joint finite-cylinder law of both exteriors and the core, integrated
against an arbitrary statistic. The two buffers are summed out exactly. -/
theorem projection (P : Family) (n a L m b : ℕ) (hn : n = a+L+m+L+b)
    (f : Word → Word → Word → ℝ) :
    (∑ x : Atom P n, ref P n x * f (outside a L m (List.ofFn x.val)).1
      (coreAt a L m (List.ofFn x.val)) (outside a L m (List.ofFn x.val)).2) =
    ∑ u : Raw a, ∑ j : Raw m, ∑ v : Raw b,
      triple P L L (List.ofFn u) (List.ofFn j) (List.ofFn v) * f (List.ofFn u) (List.ofFn j) (List.ofFn v) := by
  have hn' : n = a+(L+(m+(L+b))) := by omega
  clear hn
  subst n
  rw [sum_ref_stat P _ (fun x => f (outside a L m (List.ofFn x)).1 (coreAt a L m (List.ofFn x)) (outside a L m (List.ofFn x)).2)]
  unfold marginal
  rw [sum5 _ _ _ _ (fun x => mass P x * f (outside a L m x).1 (coreAt a L m x) (outside a L m x).2)]
  have c (u : Raw a) (s : Raw L) (j : Raw m) (t : Raw L) (v : Raw b) := congrArg Prod.fst (recover u s j t v)
  have e (u : Raw a) (s : Raw L) (j : Raw m) (t : Raw L) (v : Raw b) := congrArg Prod.snd (recover u s j t v)
  dsimp only [Prod.fst,Prod.snd] at c e
  simp only [List.append_assoc] at c e
  simp only [c,e,triple,joint,Finset.sum_mul,List.append_assoc]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]

private theorem sum_event (P : Family) (n a L : ℕ) (J : Word) (f : Atom P n → ℝ) :
    ∑ x ∈ event P n a L J, ref P n x * f x =
    ∑ x : Atom P n, ref P n x * (if coreAt a L J.length (List.ofFn x.val) = J then f x else 0) := by
  simp only [event,Finset.sum_filter,mul_ite,mul_zero]

theorem filtered_projection (P : Family) (n a L b : ℕ) (J : Word) (hn : n = a+L+J.length+L+b)
    (F : Word × Word → ℝ) :
    (∑ x ∈ event P n a L J, ref P n x * F (outside a L J.length (List.ofFn x.val))) =
    ∑ u : Raw a, ∑ v : Raw b, triple P L L (List.ofFn u) J (List.ofFn v) * F (List.ofFn u,List.ofFn v) := by
  rw [sum_event]
  have h := projection P n a L J.length b hn (fun u j v => if j=J then F (u,v) else 0)
  rw [h]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  have eq (j : Raw J.length) : List.ofFn j = J ↔ j = J.get := by
    conv_lhs => rhs; rw [←List.ofFn_get J]
    exact List.ofFn_injective.eq_iff
  simp only [eq,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,List.ofFn_get]

theorem sum_triple_core (P : Family) (L m : ℕ) (u v : Word) :
    (∑ j : Raw m, triple P L L u (List.ofFn j) v) = joint P (L+(m+L)) u v := by
  unfold triple joint
  rw [sum_split L (m+L) (fun z => mass P (u++z++v))]
  have split (s : Raw L) := sum_split m L (fun z => mass P (u++(List.ofFn s++z)++v))
  simp_rw [split]
  conv_lhs => arg 2; intro j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [List.append_assoc]

theorem outside_projection (P : Family) (n a L m b : ℕ) (hn : n = a+L+m+L+b)
    (F : Word × Word → ℝ) :
    (∑ x : Atom P n, ref P n x * F (outside a L m (List.ofFn x.val))) =
    ∑ u : Raw a, ∑ v : Raw b, joint P (L+(m+L)) (List.ofFn u) (List.ofFn v) * F (List.ofFn u,List.ofFn v) := by
  rw [projection P n a L m b hn (fun u _ v => F (u,v))]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,sum_triple_core]

theorem event_mass (P : Family) (hP : Stationary P) (n a L b : ℕ) (J : Word)
    (hn : n = a+L+J.length+L+b) :
    ∑ x ∈ event P n a L J, ref P n x = mass P J := by
  have h := filtered_projection P n a L b J hn (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  unfold triple joint
  have reduce (u : Raw a) :
      (∑ v : Raw b, ∑ t : Raw L, ∑ s : Raw L,
        mass P (List.ofFn u ++ List.ofFn s ++ (J ++ List.ofFn t ++ List.ofFn v))) =
      ∑ s : Raw L, mass P (List.ofFn u ++ (List.ofFn s ++ J)) := by
    rw [Finset.sum_comm]
    have inner (t : Raw L) :
        (∑ v : Raw b, ∑ s : Raw L, mass P (List.ofFn u ++ List.ofFn s ++ (J ++ List.ofFn t ++ List.ofFn v))) =
        ∑ s : Raw L, mass P ((List.ofFn u ++ List.ofFn s ++ J) ++ List.ofFn t) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      simpa only [List.append_assoc] using sum_suffix P hP b ((List.ofFn u ++ List.ofFn s ++ J) ++ List.ofFn t)
    simp_rw [inner]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simpa only [List.append_assoc] using sum_suffix P hP L (List.ofFn u ++ List.ofFn s ++ J)
  simp_rw [reduce]
  rw [Finset.sum_comm]
  simp only [sum_prefix P hP]

theorem fiber_bounds {P : Family} {g L : ℕ} {c C : ℝ} (hc : 0<c) (hC : 0<C)
    (bounds : ProductBounds P g c C) (hL : g ≤ L) (n a b : ℕ) (J : Word)
    (hn : n = a+L+J.length+L+b) (e : Word × Word) :
    let E := fun x : Atom P n => outside a L J.length (List.ofFn x.val)
    (c^2/C)*mass P J * fiberMass (ref P n) Finset.univ E e ≤ fiberMass (ref P n) (event P n a L J) E e ∧
    fiberMass (ref P n) (event P n a L J) E e ≤ (C^2/c)*mass P J * fiberMass (ref P n) Finset.univ E e := by
  dsimp only
  let F (pair : Word × Word) : ℝ := if pair=e then 1 else 0
  have ht := filtered_projection P n a L b J hn F
  have he := outside_projection P n a L J.length b hn F
  have fm (A : Finset (Atom P n)) :
      fiberMass (ref P n) A (fun x => outside a L J.length (List.ofFn x.val)) e =
      ∑ x ∈ A, ref P n x * F (outside a L J.length (List.ofFn x.val)) := by
    simp [F,fiberMass,mul_ite]
  simp only [fm,ht,he,Finset.mul_sum]
  have Fp (x) : 0 ≤ F x := by dsimp [F]; split <;> norm_num
  have one (u v : Word) :
      (c^2/C)*mass P J * joint P (L+(J.length+L)) u v ≤ triple P L L u J v ∧
      triple P L L u J v ≤ (C^2/c)*mass P J * joint P (L+(J.length+L)) u v := by
    have h := triple_bounds hc hC bounds hL hL u J v
    have he := bounds (L+(J.length+L)) (by omega) u v
    have ml := (P J).property.1
    constructor
    · calc
        _ ≤ (c^2/C)*mass P J*(C * mass P u * mass P v) :=
          mul_le_mul_of_nonneg_left he.2 (mul_nonneg (div_nonneg (sq_nonneg c) hC.le) ml)
        _ = c^2*mass P u*mass P J*mass P v := by field_simp
        _ ≤ _ := h.1
    · calc
        _ ≤ C^2*mass P u*mass P J*mass P v := h.2
        _ = (C^2/c)*mass P J*(c * mass P u * mass P v) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left he.1 (mul_nonneg (div_nonneg (sq_nonneg C) hc.le) ml)
  constructor
  · exact Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (one (List.ofFn u) (List.ofFn v)).1 (Fp (List.ofFn u,List.ofFn v))))
  · exact Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (one (List.ofFn u) (List.ofFn v)).2 (Fp (List.ofFn u,List.ofFn v))))

theorem compared {P : Family} (hP : Stationary P) {g L : ℕ} {c C θ ε : ℝ} (hc : 0<c) (hC : 0<C)
    (bounds : ProductBounds P g c C) (hL : g ≤ L) (n a b : ℕ) (J K : Word)
    (hlen : J.length=K.length) (hne : J ≠ K) (hn : n = a+L+J.length+L+b)
    (hK : 0 < mass P K) (hcap : θ * mass P J ≤ ε * mass P K) :
    Compared (ref P n) θ (C^2/c) (c^2/C) ε (cell P n a L J K) := by
  have hnK := hlen ▸ hn
  have j := event_mass P hP n a L b J hn
  have k := event_mass P hP n a L b K hnK
  constructor
  · apply Finset.disjoint_left.mpr
    intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (hlen.symm ▸ (Finset.mem_filter.mp h2).2))
  · simpa only [cell,k] using hK
  · simpa only [cell,j,k] using hcap
  · intro e
    simpa only [cell,j] using (fiber_bounds hc hC bounds hL n a b J hn e).2
  · intro e
    simpa only [cell,k,hlen] using (fiber_bounds hc hC bounds hL n a b K hnK e).1

private theorem read_right {a a' L m t : ℕ} (h : a+L+m+L ≤ a') (x : Word) :
    coreAt a' L t x = coreAt (a'-(a+L+m+L)) L t (outside a L m x).2 := by
  simp only [coreAt,outside,List.drop_drop]
  rw [Nat.add_sub_of_le h]

theorem separated (P : Family) (n a a' L : ℕ) (J K : Word) (h : a+L+J.length+L ≤ a') :
    separate (cell P n a L J K) (cell P n a' L J K) := by
  intro x y he
  have eq := congrArg Prod.snd he
  change (outside a L J.length (List.ofFn x.val)).2 = (outside a L J.length (List.ofFn y.val)).2 at eq
  have core (t : ℕ) : coreAt a' L t (List.ofFn x.val) = coreAt a' L t (List.ofFn y.val) := by
    rw [read_right (m:=J.length) h,eq,←read_right h]
  simp only [cell,event,Finset.mem_filter,Finset.mem_univ,true_and,core]

/-- Deterministic disjoint grid, visiting the k padded cells from left to right. -/
def cells (P : Family) (k L : ℕ) (J K : Word) :=
  let w := J.length+2*L
  (List.range k).map (fun i => cell P (k*w) (i*w) L J K)

theorem cells_length (P : Family) (k L : ℕ) (J K : Word) : (cells P k L J K).length=k := by simp [cells]

theorem cells_separate (P : Family) (k L : ℕ) (J K : Word) : (cells P k L J K).Pairwise separate := by
  apply List.pairwise_map.mpr
  apply (List.pairwise_lt_range (n:=k)).imp
  intro i j h
  apply separated
  calc
    _ = (i+1)*(J.length+2*L) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

theorem in_grid {P : Family} {k L : ℕ} {J K : Word} {z} (h : z ∈ cells P k L J K) :
    ∃ a b, z=cell P (k*(J.length+2*L)) a L J K ∧ k*(J.length+2*L)=a+L+J.length+L+b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have hi' := List.mem_range.mp hi
  let w := J.length+2*L
  refine ⟨i*w,(k-(i+1))*w,rfl,?_⟩
  have hs : i+1+(k-(i+1))=k := by omega
  calc
    _ = (i+1+(k-(i+1)))*w := by rw [hs]
    _ = _ := by dsimp [w]; ring

/-- Entropy of the output index of an actual deterministic raw cut, given
the whole original unmarked word observation, in bits. -/
def cutCost (d : ℝ) (x : Word) (a : ℕ) : ℝ :=
  let u := x.take a
  let v := x.drop a
  BDC.Localization.conditionalCutEntropy (BDC.RowSplit.seamTable d (1-d) u.get v.get) (u.length+1)

def oldCost {P : Family} {n : ℕ} (d : ℝ) (w : ℕ) (z : Cell (Atom P n) (Word × Word)) (x : Atom P n) :=
  let a := (z.exterior x).1.length
  cutCost d (List.ofFn x.val) a + cutCost d (List.ofFn x.val) (a+w)

/-- Two outstanding row estimates on the *specified* grid. The first is a
deterministic comparison for an actual edit history. The second charges
only the two cut posteriors of an original eligible word. -/
structure RowEstimates (d : ℝ) (P : Family) (L : ℕ) (A D : ℝ) : Prop where
  path : ∀ J K : Word, J.length = K.length → J ≠ K → 0 < mass P J → 0 < mass P K →
    ∀ k, let w := J.length+2*L
    let s (x : Atom P (k*w)) := rowScore d (1-d) (retained d P) (List.ofFn x.val)
    let delta := rowScore d (1-d) (retained d P) K - rowScore d (1-d) (retained d P) J
    ∀ x y moved, BDC.CoupledEdit.Path (cells P k L J K) x y moved →
      s x + (moved.map (fun z => delta-A-oldCost d w z x)).sum ≤ s y
  old : ∀ n a b (J : Word), n = a+L+J.length+L+b → 0 < mass P J →
    ∑ x ∈ event P n a L J, ref P n x * (cutCost d (List.ofFn x.val) a +
      cutCost d (List.ofFn x.val) (a+(J.length+2*L))) ≤ D*mass P J

private theorem list_lower {α : Type*} (cs : List α) (v : ℝ) (f : α → ℝ)
    (h : ∀ a ∈ cs, v ≤ f a) : cs.length * v ≤ (cs.map f).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,List.map_cons,List.sum_cons]
    linarith [ih (fun c' h' => h c' (List.mem_cons_of_mem _ h')), h c (by simp)]

set_option maxHeartbeats 850000 in
/-- All grid probabilities and the perturbation coupling are discharged
here. Only estimates about true raw rows and their posterior cuts enter. -/
theorem geometry_of_rows {d : ℝ} (P : Family) (hP : Stationary P) (g : ℕ) {c C : ℝ}
    (hc : 0<c) (hC : 0<C) (bounds : ProductBounds P g c C)
    {A D H : ℝ} (hH : 0 ≤ H) (seam : ∀ n m, BDC.MeanScore.seam d P n m ≤ H)
    (er : RowEstimates d P g A D) : BDC.Variational.FiniteEditGeometry d P g c C := by
  refine ⟨H,A+D,hH,seam,?_⟩
  intro J K hlen ne hJ hK
  dsimp only
  intro k
  let w := J.length+2*g
  let n := k*w
  let cs := cells P k g J K
  let θ := (1/20:ℝ)*min 1 (mass P K / mass P J)
  let delta := rowScore d (1-d) (retained d P) K - rowScore d (1-d) (retained d P) J
  obtain ⟨ht,ht1,cap⟩ := BDC.Variational.propensity hJ hK (by norm_num : 0<(1/20:ℝ)) (by norm_num : (1/20:ℝ)<1)
  have comp (z) (hz : z ∈ cs) : Compared (ref P n) θ (C^2/c) (c^2/C) (1/20) z := by
    obtain ⟨a,b,rfl,hn⟩ := in_grid hz
    exact compared hP hc hC bounds le_rfl _ a b J K hlen ne hn hK cap
  have sm (z) (hz : z ∈ cs) : ∑ x ∈ z.source, ref P n x = mass P J := by
    obtain ⟨a,b,rfl,hn⟩ := in_grid hz
    exact event_mass P hP n a g b J hn
  let f (z : Cell (Atom P n) (Word × Word)) (x : Atom P n) := delta-A-oldCost d w z x
  have gain (z) (hz : z ∈ cs) : mass P J*(delta-A-D) ≤ ∑ x ∈ z.source, ref P n x * f z x := by
    obtain ⟨a,b,rfl,hn⟩ := in_grid hz
    have old := er.old n a b J hn hJ
    have start (x : Atom P n) : ((cell P (k*(J.length+2*g)) a g J K).exterior x).1.length=a := by
      simp only [cell,outside,List.length_take,List.length_ofFn]
      exact min_eq_left (by dsimp [n,w] at *; omega)
    simp only [f,oldCost,start,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
    simp only [cell] at *
    rw [event_mass P hP n a g b J hn]
    dsimp [n,w] at old ⊢
    linear_combination (norm := (ring_nf; rfl)) old
  have combined : k*(mass P J*(delta-A-D)) ≤ (cs.map (fun z => ∑ x ∈ z.source, ref P n x*f z x)).sum := by
    rw [←cells_length P k g J K]
    exact list_lower cs _ _ gain
  let s (x : Atom P n) := rowScore d (1-d) (retained d P) (List.ofFn x.val)
  have improve := BDC.CoupledEdit.old_word_gain (ref P n) (fun x => ref_pos x) ht.le ht1
    (div_pos (sq_pos_of_pos hc) hC) f s cs (cells_separate P k g J K) comp (er.path J K hlen ne hJ hK k)
  refine ⟨⟨cs,cells_length P k g J K,cells_separate P k g J K,comp,sm,?_⟩⟩
  change _ + k*(θ*mass P J)*(delta-(A+D)) ≤ _
  calc
    _ = (∑ x, ref P n x * s x) + θ*(k*(mass P J*(delta-A-D))) := by ring
    _ ≤ _ := (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left combined ht.le)).trans improve

end
end BDC.RawGrid
