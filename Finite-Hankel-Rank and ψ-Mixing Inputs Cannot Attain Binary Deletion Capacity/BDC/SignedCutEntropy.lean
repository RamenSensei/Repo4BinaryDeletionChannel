import BDC.LemmaFour
import BDC.EntropyMaps

/-! The integer error in TIT (6), under the original raw/mask experiment
conditioned on a supported core. Finite support permits an actual signed
histogram with no truncation of negative errors. -/
namespace BDC.SignedCutEntropy

open Finset BDC.Localization BDC.Subadditivity BDC.RowSplit BDC.EntropyMaps
noncomputable section

/-- Shannon entropy in bits of the histogram of C - ĉ. Its integer bins
run from minus the largest estimate through the largest possible true cut. -/
def signedEntropy {Ω O : Type*} [Fintype Ω] [Fintype O] (w : Ω → ℝ)
    (obs : Ω → O) (cut : Ω → ℕ) (est : O → ℕ) (t : ℕ) : ℝ :=
  let center := univ.sup est
  entropy (fun j : Fin (t+center+1) => mass w (fun z =>
    (cut z : ℤ) - est (obs z) = (j.val : ℤ) - center))

private theorem push_event {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (w : X → ℝ) (f : X → Y) (A : Y → Prop) :
    mass (push f w) A = mass w (fun x => A (f x)) := by
  classical
  simpa [mass, mul_ite] using weighted w f (fun y => if A y then (1:ℝ) else 0)

private theorem push_atom {X Y : Type*} [Fintype X] [DecidableEq Y]
    (w : X → ℝ) (f : X → Y) (y : Y) : push f w y = mass w (fun x => f x=y) := by
  classical
  unfold push mass; apply sum_congr rfl; intro x _; by_cases h : f x = y <;> simp [h]

private theorem push_nonnegative {X Y : Type*} [Fintype X] [DecidableEq Y]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (f : X → Y) (y : Y) : 0 ≤ push f w y := by
  unfold push
  exact sum_nonneg fun x _ => by split <;> first | exact hw x | exact le_rfl

/-- Conditioning on the full observation can only reduce the entropy of
the signed error, because the estimate is a function of that observation.
The same tail estimate bounds the entropy of the integer error itself. -/
theorem signed_chain {Ω O : Type*} [Fintype Ω] [Fintype O]
    (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z) (h1 : ∑ z, w z = 1)
    (obs : Ω → O) (cut : Ω → ℕ) (est : O → ℕ) (t : ℕ) (hc : ∀ z, cut z ≤ t)
    {B b : ℝ} (hB : 0 < B) (hb : 0 < b)
    (tail : ∀ u : ℝ, 0 ≤ u → mass w (fun z => u < (errorSize (est (obs z)) (cut z) : ℝ)) ≤
      B * Real.exp (-b*u)) :
    conditionalCutEntropy (cutJoint w obs cut) (t+1) ≤ signedEntropy w obs cut est t ∧
    signedEntropy w obs cut est t ≤ Real.log 3 / Real.log 2 + B / (1-Real.exp (-b)) := by
  classical
  let m := univ.sup est
  have hm (o) : est o ≤ m := le_sup (mem_univ o)
  let pair (z : Ω) : O × Fin (t+1) := (obs z, ⟨cut z, Nat.lt_succ_of_le (hc z)⟩)
  let code (v : O × Fin (t+1)) : Fin (t+m+1) :=
    ⟨v.2.val + m - est v.1, by have := v.2.isLt; omega⟩
  let E := fun z => code (pair z)
  have bin (z j) : E z = j ↔ (cut z : ℤ) - est (obs z) = ((j : Fin (t+m+1)).val : ℤ) - m := by
    have := hm (obs z)
    change (code (pair z) = j) ↔ _
    rw [Fin.ext_iff]; change cut z+m-est (obs z) = j.val ↔ _; omega
  have hist : signedEntropy w obs cut est t = entropy (push E w) := by
    change entropy (fun j : Fin (t+m+1) => mass w (fun z => (cut z : ℤ)-est (obs z) = (j.val:ℤ)-m)) = _
    apply congrArg entropy; funext j; unfold mass push
    apply sum_congr rfl
    intro z _; by_cases h : E z = j
    · simp [h,(bin z j).mp h]
    · simp [h,mt (bin z j).mpr h]
  let J := push pair w
  have nn := push_nonnegative w hw pair
  have tot : ∑ z, J z = 1 := (sum_push pair w).trans h1
  have inj : Function.Injective (fun v : O × Fin (t+1) => (v.1,code v)) := by
    rintro ⟨o,i⟩ ⟨o',j⟩ eq
    have e : o = o' := congrArg Prod.fst eq
    subst o'
    have v := congrArg (fun q : O × Fin (t+m+1) => q.2.val) eq
    change i.val+m-est o=j.val+m-est o at v
    have := hm o
    have ij : i.val = j.val := by omega
    exact Prod.ext rfl (Fin.ext ij)
  have pcode : push code J = push E w := by
    funext j; rw [push_atom, push_atom]; exact push_event w pair (fun v => code v=j)
  have table : cutJoint J Prod.fst (fun v => v.2.val) = cutJoint w obs cut := by
    funext o i; exact push_event w pair (fun v => v.1=o ∧ v.2.val=i)
  have difference := hidden_index_entropy J Prod.fst (fun v => v.2.val) (t+1)
    (fun v => v.2.isLt) (fun x y eq => Prod.ext (congrArg (fun q : O × ℕ => q.1) eq) (Fin.ext (congrArg (fun q : O × ℕ => q.2) eq)))
  rw [table] at difference
  rw [hist]
  constructor
  · have a := entropy_injective_pair J nn tot Prod.fst code inj
    rw [pcode] at a
    have marg : (fun o => mass J (fun v => v.1=o)) = push Prod.fst J := funext fun o => (push_atom J Prod.fst o).symm
    rw [marg] at difference
    linarith
  · let Q := push E w
    have nQ := push_nonnegative w hw E
    have tQ : ∑ e, Q e = 1 := (sum_push E w).trans h1
    let unitObs := fun _ : Fin (t+m+1) => ()
    have eq := hidden_index_entropy Q unitObs Fin.val (t+m+1) (fun i => i.isLt)
      (fun x y eq => Fin.ext (congrArg Prod.snd eq))
    have no_obs : entropy (fun o => mass Q (fun x => unitObs x = o)) = 0 := by
      simp [entropy, unitObs, mass, tQ]
    rw [no_obs, sub_zero] at eq
    rw [←eq]
    apply BDC.TailEntropy.tail_entropy Q nQ tQ unitObs Fin.val (t+m) (fun i => i.isLt)
      (fun _ => m) hB hb
    intro u hu
    change mass (push E w) (fun i => u < (errorSize m i.val : ℝ)) ≤ _
    rw [push_event]
    have same (z) : errorSize m (E z).val = errorSize (est (obs z)) (cut z) := by
      have := hm (obs z)
      change errorSize m (cut z+m-est (obs z)) = _
      unfold errorSize; omega
    simpa only [same] using tail u hu


open BDC.Channel BDC.Information BDC.MaskWindow BDC.CoreCondition BDC.Estimator
open BDC.CyclicGeometry BDC.Source BDC.Bidirectional BDC.SeamLaw BDC.OldCharge BDC.RawGrid
open BDC.Cylinders (Stationary Family)

/-- All terms of (6) on the supported core event in the original sample. -/
def EquationSix {P : Family} (S : System P) (d : ℝ) (right : Bool) (dec : Decoder) (D : ℝ) : Prop :=
  ∀ (i : Fin S.h) (a g k l : ℕ), S.h+S.G≤g → ∀ v : Raw k,
    let n := a+g+k+l
    let t := if right then n-a else a
    let p := if right then l else a+g
    let π := marginal (S.phases i) n
    let E := fun x : Raw n => ((List.ofFn x).drop p).take k = List.ofFn v
    let W := fun z : Raw n × Raw n => core p k v (sites z.1 z.2)
    let w := givenCore (lawAt S d i n) W
    let cut := fun z : Raw n × Raw n => cnt (sites z.1 z.2) t
    let guess := fun q : Raw n × Out n => dec t (List.ofFn q.1) (word n q.2)
    0<mass π E →
      let H := conditionalCutEntropy (cutJoint w (observe n) cut) (t+1)
      let errorH := signedEntropy w (observe n) cut guess t
      (∑ x, givenCore π E x * cutCost d (List.ofFn x) t) = H ∧ H ≤ errorH ∧ errorH ≤ D

private theorem from_localization {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P)
    (right : Bool) (dec : Decoder) {B b : ℝ} (hB : 0<B) (hb : 0<b)
    (tail : Tail S d right dec B b)
    (old : LemmaFour.OldEntropy S d right (Real.log 3 / Real.log 2 + B / (1-Real.exp (-b)))) :
    EquationSix S d right dec (Real.log 3 / Real.log 2 + B / (1-Real.exp (-b))) := by
  intro i a g k l hg v
  let n := a+g+k+l
  let t := if right then n-a else a
  let p := if right then l else a+g
  let π := marginal (S.phases i) n
  let E := fun x : Raw n => ((List.ofFn x).drop p).take k = List.ofFn v
  let W := fun z : Raw n × Raw n => core p k v (sites z.1 z.2)
  let w := lawAt S d i n
  let cut := fun z : Raw n × Raw n => cnt (sites z.1 z.2) t
  let guess := fun q : Raw n × Out n => dec t (List.ofFn q.1) (word n q.2)
  dsimp only
  intro pos
  change 0<mass π E at pos
  have eq : W = (fun z : Raw n × Raw n => E z.1) := by
    funext z;unfold W E core; simp [raw,sites,List.map_take,List.map_drop,List.map_ofFn,Function.comp_def]
  have den : mass w W = mass π E := by rw [eq]; exact raw_event (by ring) π E
  have wp : 0<mass w W := den ▸ pos
  have wn (z) : 0 ≤ givenCore w W z := by
    unfold givenCore;split <;> first | exact div_nonneg (law_nonneg hd.le (sub_nonneg.mpr hd1.le) _ n z) wp.le | rfl
  have wt : ∑ z, givenCore w W z=1 := by
    have e := givenCore_mass w W (fun _ => True)
    simp only [and_true,div_self wp.ne'] at e; simpa [mass] using e
  have obs (z : Raw n × Raw n) : guess (observe n z)=dec t (raw (sites z.1 z.2)) (trace (sites z.1 z.2)) := by
    unfold guess; rw [observe_word]; simp [observe,raw,sites,List.map_ofFn,Function.comp_def]
  refine ⟨(old i a g k l hg v pos).1.symm, ?_⟩
  apply signed_chain (givenCore w W) wn wt (observe n) cut guess t (fun z => count_le _ _) hB hb
  intro u hu
  simpa only [obs,cut,err] using tail.2 i a g k l hg v wp u hu

/-- The same constants and the same two estimators give (4) and the entire
entropy chain (6), for all phases, all cuts and every supported opposite core. -/
theorem localization {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P)
    (hP : Stationary P) (positive : 0<BDC.Rate.rate d P) :
    ∃ B b : ℝ, 0<B ∧ 0<b ∧ ∀ right : Bool, ∃ A : ℕ, 0<A ∧
      let dec := if right then rightDecoder hd1.le P A else estimate d hd1.le P A
      Tail S d right dec B b ∧ EquationSix S d right dec (Real.log 3 / Real.log 2 + B / (1-Real.exp (-b))) := by
  obtain ⟨B,b,hB,hb,both⟩ := LemmaFour.localization hd hd1 S hP positive
  refine ⟨B,b,hB,hb,?_⟩
  intro dir
  obtain ⟨A,hA,hT,hE⟩ := both dir
  exact ⟨A,hA,hT,from_localization hd hd1 S dir _ hB hb hT hE⟩

end
end BDC.SignedCutEntropy
