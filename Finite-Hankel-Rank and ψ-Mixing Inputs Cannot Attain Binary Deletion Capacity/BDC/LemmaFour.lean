import BDC.Bidirectional
import BDC.TailEntropy
import BDC.Variational

/-! Reader-facing TIT Lemma 4, (4) and (6), on the actual finite raw word,
its deletion masks and its unmarked trace. -/
namespace BDC.LemmaFour
open BDC.Channel BDC.Information BDC.Localization BDC.MaskWindow BDC.CoreCondition BDC.Estimator
open BDC.CyclicGeometry BDC.Source BDC.Bidirectional BDC.SeamLaw BDC.OldCharge BDC.RawGrid
open BDC.Cylinders (Stationary Family)
noncomputable section

/-- Both sides of the entropy identity are in bits. The marginal of the
indicator of the core is taken in the original, unedited input law. -/
def OldEntropy {P : Family} (S : System P) (d : ℝ) (right : Bool) (D : ℝ) : Prop :=
  ∀ (i : Fin S.h) (a g k l : ℕ), S.h+S.G≤g → ∀ v : Raw k,
    let n := a+g+k+l
    let t := if right then n-a else a
    let p := if right then l else a+g
    let E := fun x : Raw n => ((List.ofFn x).drop p).take k = List.ofFn v
    let π := marginal (S.phases i) n
    let w := lawAt S d i n
    let W := fun z : Raw n × Raw n => core p k v (sites z.1 z.2)
    0<mass π E →
      let H := conditionalCutEntropy (cutJoint (givenCore w W) (observe n) (fun z => cnt (sites z.1 z.2) t)) (t+1)
      H = (∑ x, givenCore π E x*cutCost d (List.ofFn x) t) ∧ H≤D

private theorem from_tail {P : Family} {d : ℝ} (hd : 0<d) (hd1 : d<1) (S : System P)
    (right : Bool) (dec : Decoder) {B b : ℝ} (hB : 0<B) (hb : 0<b) (tail : Tail S d right dec B b) :
    OldEntropy S d right (Real.log 3/Real.log 2+B/(1-Real.exp (-b))) := by
  intro i a g k l hg v
  let n := a+g+k+l
  let t := if right then n-a else a
  let p := if right then l else a+g
  let E := fun x : Raw n => ((List.ofFn x).drop p).take k = List.ofFn v
  let W := fun z : Raw n × Raw n => core p k v (sites z.1 z.2)
  let π := marginal (S.phases i) n
  let w := lawAt S d i n
  dsimp only
  intro pos
  change 0<mass π E at pos
  have eq : W = (fun z : Raw n × Raw n => E z.1) := by
    funext z;unfold W E core; simp [raw,sites,List.map_take,List.map_drop,List.map_ofFn,Function.comp_def]
  have den : mass w W = mass π E := by rw [eq];exact raw_event (by ring) π E
  have pos' : 0<mass w W := den ▸ pos
  have nni (x) : 0≤givenCore π E x := by
    unfold givenCore;split <;> first | exact div_nonneg (marginal_nonneg _ _ _) pos.le | rfl
  have nn (z) : 0≤givenCore w W z := by
    unfold givenCore;split <;> first | exact div_nonneg (law_nonneg hd.le (sub_nonneg.mpr hd1.le) _ n z) pos'.le | rfl
  have wt : ∑ z, givenCore w W z=1 := by
    have e := givenCore_mass w W (fun _ => True)
    simp only [and_true,div_self pos'.ne'] at e; simpa [mass] using e
  have ht : t≤n := by dsimp [t,n];split <;> omega
  change _ ∧ conditionalCutEntropy (cutJoint (givenCore w W) (observe n) (fun z => cnt (sites z.1 z.2) t)) (t+1) ≤ _
  constructor
  · change conditionalCutEntropy (cutJoint (givenCore w W) _ _) (t+1)=_
    rw [eq,show givenCore w (fun z => E z.1)=maskLaw (givenCore π E) d (1-d) from conditional_mask (by ring) π E]
    exact whole_cost hd.le hd1.le n t ht _ nni
  · let guess (q : Raw n × BDC.Subadditivity.Out n) := dec t (List.ofFn q.1) (BDC.Subadditivity.word n q.2)
    have obs (z : Raw n × Raw n) : guess (observe n z)=dec t (raw (sites z.1 z.2)) (trace (sites z.1 z.2)) := by
      unfold guess;rw [observe_word];simp [observe,raw,sites,List.map_ofFn,Function.comp_def]
    apply TailEntropy.tail_entropy _ nn wt _ _ t (fun z => Nat.lt_succ_of_le (count_le (sites z.1 z.2) t)) guess hB hb
    intro u hu
    simpa only [obs,err] using tail.2 i a g k l hg v pos' u hu

private theorem increase_tail {P : Family} {S : System P} {d : ℝ} {dir : Bool} {dec : Decoder}
    {B b C c : ℝ} (h : Tail S d dir dec B b) (hB : 0≤B) (up : B≤C) (lo : c≤b) : Tail S d dir dec C c := by
  have le (u : ℝ) (hu : 0≤u) : B*Real.exp (-b*u) ≤ C*Real.exp (-c*u) := by
    apply mul_le_mul up _ (Real.exp_pos _).le (hB.trans up)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg lo) hu
  constructor
  · intro i n t ht u hu;exact (h.1 i n t ht u hu).trans (le u hu)
  · intro i a g k l hg v;dsimp only;intro pos u hu;exact (h.2 i a g k l hg v pos u hu).trans (le u hu)

/-- Common constants for both orientations and every genuine cyclic phase.
All positive opposite-side raw cores are allowed at arbitrary positions
beyond the guard, with no phase-grid or core-length divisibility condition. -/
theorem localization {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P)
    (hP : Stationary P) (positive : 0<BDC.Rate.rate d P) :
    ∃ B b : ℝ, 0<B ∧ 0<b ∧ ∀ right : Bool, ∃ A : ℕ, 0<A ∧
      Tail S d right (if right then rightDecoder hd1.le P A else estimate d hd1.le P A) B b ∧
      OldEntropy S d right (Real.log 3/Real.log 2+B/(1-Real.exp (-b))) := by
  have letters (bit : Bool) : 0<BDC.Cylinders.mass P [bit] := by
    by_contra! h
    have z := BDC.Variational.unary_rate hd.le hd1.le P hP bit (le_antisymm h (P _).property.1)
    linarith
  choose A B b aPos bp sp bound using tails hd hd1 S hP letters positive
  let U := max (B false) (B true)
  let c := min (b false) (b true)
  have hu : 0<U := (bp false).trans_le (le_max_left ..)
  have hc : 0<c := lt_min (sp false) (sp true)
  refine ⟨U,c,hu,hc,?_⟩;intro right
  have leU : B right≤U := by cases right <;> first | exact le_max_left .. | exact le_max_right ..
  have lec : c≤b right := by cases right <;> first | exact min_le_left .. | exact min_le_right ..
  have t := increase_tail (bound right) (bp right).le leU lec
  exact ⟨A right,aPos right,t,from_tail hd hd1 S right _ hu hc t⟩

def singlePhase (P : Family) (hP : Stationary P) (g : ℕ) {c C : ℝ} (hc : 0<c)
    (hC : 0<C) (bounds : ProductBounds P g c C) : System P where
  h := 1
  positive := by decide
  phases := fun _ => P
  consistent := fun _ => ⟨hP.1,fun w => (P w).property.1,hP.2.2⟩
  move := fun _ w => (hP.2.1 w).symm
  average := fun w => by simp
  G := g
  divisible := one_dvd _
  c := c
  C := C
  lower_pos := hc
  upper_pos := hC
  aligned := fun _ j hj _ u v _ _ => bounds j hj u v

/-- Ordinary stationary source specialization, with the original input law
at its single phase. -/
theorem ordinary {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family)
    (hP : Stationary P) (positive : 0<BDC.Rate.rate d P)
    (g : ℕ) {c C : ℝ} (hc : 0<c) (hC : c≤C) (bounds : ProductBounds P g c C) :
    let S := singlePhase P hP g hc (hc.trans_le hC) bounds
    ∃ B b : ℝ, 0<B ∧ 0<b ∧ ∀ right : Bool, ∃ A : ℕ, 0<A ∧
      Tail S d right (if right then rightDecoder hd1.le P A else estimate d hd1.le P A) B b ∧
      OldEntropy S d right (Real.log 3/Real.log 2+B/(1-Real.exp (-b))) :=
  localization hd hd1 _ hP positive

end
end BDC.LemmaFour
