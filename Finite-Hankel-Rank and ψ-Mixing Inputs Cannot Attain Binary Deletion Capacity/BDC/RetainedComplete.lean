import BDC.RetainedUnary
import BDC.CyclicProbe
import BDC.LemmaFour

/-! TIT Lemma 2 in both directions. The infinite survivor-offset mass sums
over the unobserved survivor prefix. The finite mass additionally requires
the entire requested fragment to fit in the exterior's actual unmarked output.
A probe's phase is indexed at its first chronological site in both formulas. -/
namespace BDC.RetainedComplete
open BDC.Cylinders BDC.Source BDC.Information BDC.Thinning BDC.CyclicGeometry BDC.FiniteMixing
open Fin.NatCast
open scoped ENNReal BigOperators
noncomputable section

def full (d : ℝ) (F : Word → ℝ) (o : ℕ) (y : Word) : ℝ :=
  (exactSum o (fun t => read (ENNReal.ofReal d) (t++y) (fun v => ENNReal.ofReal (F v)))).toReal

def truncated (d : ℝ) (F : Word → ℝ) (n o : ℕ) (y : Word) : ℝ :=
  ∑ x : Raw n, F (List.ofFn x) * Channel.expect d (1-d) (List.ofFn x) (markedAt o y)

def forwardContext {P : Family} (S : System P) (i : Fin S.h) (u v : Word) :=
  mass (S.phases i) (u++v)

/-- The fragment and its raw context are read outwards. In chronological
order the exterior precedes the probe, so its first phase moves back |v|. -/
def backwardContext {P : Family} (S : System P) (i : Fin S.h) (u v : Word) :=
  letI : NeZero S.h := ⟨S.positive.ne'⟩
  mass (S.phases (i-(v.length:Fin S.h))) (v.reverse++u)

/-- The bounds include impossible probes. For a supported probe, division
by its own raw probability gives the ordinary conditional probabilities. -/
def Dominated (d K p : ℝ) (F Q : Word → ℝ) :=
  ∀ y o, full d F o y ≤ K*p*Q y ∧ ∀ n, truncated d F n o y ≤ K*p*Q y

theorem conditional {d K p : ℝ} {F Q : Word→ℝ} (h : Dominated d K p F Q) (hp : 0<p) (y : Word) (o : ℕ) :
    full d F o y / p ≤ K*Q y ∧ ∀ n, truncated d F n o y / p ≤ K*Q y := by
  obtain ⟨f,t⟩ := h y o
  exact ⟨(div_le_iff₀ hp).mpr (by simpa only [mul_right_comm] using f),
    fun n => (div_le_iff₀ hp).mpr (by simpa only [mul_right_comm] using t n)⟩

private theorem mono {d K L p : ℝ} {F Q : Word→ℝ} (h : Dominated d K p F Q) (le : K≤L)
    (pn : 0≤p) (qn : ∀ y, 0≤Q y) : Dominated d L p F Q := by
  intro y o
  let step := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le pn) (qn y)
  exact ⟨((h y o).1).trans step,fun n => ((h y o).2 n).trans step⟩

private theorem prefix_bound {P : Family} (S : System P) (hP : Stationary P) {d : ℝ}
    (hd : 0<d) (hd1 : d<1) :
    ∃ B : E, B≠⊤ ∧ ∀ i u y, read (ENNReal.ofReal d) y (fun v => S.F i (u++v)) ≤
      B*S.F i u*read (ENNReal.ofReal d) y (raw P) := by
  by_cases letters : ∀ b : Bool, 0<mass P [b]
  · exact S.conditional_upper hd hd1 hP letters
  · push Not at letters
    obtain ⟨b,hb⟩ := letters
    have z := le_antisymm hb (P [b]).property.1
    have fact := (BDC.RetainedUnary.factor S hP z).2
    refine ⟨1,ENNReal.one_ne_top,fun i u y => ?_⟩
    simp_rw [fact,read_smul,one_mul]
    exact le_rfl

private theorem forward {P : Family} (S : System P) (hP : Stationary P) {d : ℝ}
    (hd : 0<d) (hd1 : d<1) :
    ∃ B : ℝ, 0≤B ∧ ∀ i u, Dominated d B (mass (S.phases i) u) (forwardContext S i u) (retained d P) := by
  obtain ⟨B,hB,bound⟩ := prefix_bound S hP hd hd1
  let δ := ENNReal.ofReal d
  have d1 : δ<1 := by simpa [δ] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd.le).mpr hd1
  refine ⟨B.toReal,ENNReal.toReal_nonneg,fun i u y o => ?_⟩
  let f (z : Word) := S.F i (u++z)
  let H := exactSum o (fun t => read δ (t++y) f)
  let Q := fun v => read δ v (raw P)
  have fQ : Q y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (read_le_empty δ d1 _ (raw_right P hP) y)
  have finiteBound : B*S.F i u*Q y ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top) fQ
  have main : H ≤ B*S.F i u*Q y := calc
    _ ≤ exactSum o (fun t => (B*S.F i u)*Q (t++y)) := exactSum_mono o (fun t => bound i u (t++y))
    _ = _ := by rw [exactSum_smul,exactSum_left o Q (read_left δ d1 _ (raw_left P hP))]
  have realBound := ENNReal.toReal_mono finiteBound main
  have fullBound : full d (forwardContext S i u) o y ≤ B.toReal*mass (S.phases i) u*retained d P y := by
    change H.toReal ≤ _
    simpa only [ENNReal.toReal_mul, System.F,raw,ENNReal.toReal_ofReal (S.nn i u),Q,retained,δ] using realBound
  refine ⟨fullBound,fun n => ?_⟩
  have finite : ENNReal.ofReal (offsetMass d (S.phases i) u n o y) ≤ H := by
    rw [offsetMass_eq hd.le hd1.le]
    apply exactSum_mono
    intro t
    apply prefixWindow_le_read δ d1.le n f _ (t++y)
    intro w
    simpa only [f,←List.append_assoc] using S.right i (u++w)
  have nn : 0 ≤ offsetMass d (S.phases i) u n o y := Finset.sum_nonneg fun x _ =>
    mul_nonneg (S.nn i _) (Channel.expect_nonneg _ _ hd.le (sub_nonneg.mpr hd1.le) _ _
      (fun z => by unfold markedAt;split <;> norm_num))
  have small := ENNReal.toReal_mono (ne_top_of_le_ne_top finiteBound main) finite
  rw [ENNReal.toReal_ofReal nn] at small
  exact small.trans fullBound

private theorem products {P : Family} (S : System P) (hP : Stationary P) {d : ℝ}
    (hd : 0<d) (hd1 : d<1) : ∃ K : ℝ, 1≤K ∧ ∀ u v,
    retained d P u*retained d P v/K ≤ retained d P (u++v) ∧ retained d P (u++v) ≤ K*retained d P u*retained d P v := by
  by_cases letters : ∀ b : Bool, 0<mass P [b]
  · exact BDC.CyclicMean.product_constant hd hd1 S hP letters
  · push Not at letters
    obtain ⟨b,hb⟩ := letters
    have z := le_antisymm hb (P [b]).property.1
    exact ⟨1,le_rfl,fun u v => by simp [BDC.RetainedUnary.retained_factors S hP z d u v]⟩

/-- All conclusions of TIT Lemma 2 hold with one real constant in both
directions, for all cyclic phases, raw probe words, offsets and fragment
lengths, even when the stationary binary source uses only one symbol.
The finite-window output law in the last conjunct has no boundary marks. -/
theorem lemma_two {P : Family} (S : System P) (hP : Stationary P) {d : ℝ} (hd : 0<d) (hd1 : d<1) :
    ∃ K : ℝ, 1≤K ∧
      (∀ u v, retained d P u*retained d P v/K ≤ retained d P (u++v) ∧
        retained d P (u++v) ≤ K*retained d P u*retained d P v) ∧
      (∀ i u, Dominated d K (mass (S.phases i) u) (forwardContext S i u) (retained d P)) ∧
      (∀ i u, Dominated d K (mass (S.phases i) u) (backwardContext S i u) (fun y => retained d P y.reverse)) ∧
      (∀ (i : Fin S.h) (n : ℕ) (y : Word), outputMass d (1-d) (marginal (S.phases i) n) y ≤ (S.h:ℝ)*retained d P y) := by
  obtain ⟨k,kp,both⟩ := products S hP hd hd1
  obtain ⟨F,_,f⟩ := forward S hP hd hd1
  obtain ⟨B,_,b⟩ := forward S.reverse (stationary_reverse P hP) hd hd1
  let K := max k (max F B)
  have kk : k≤K := le_max_left ..
  have fK : F≤K := (le_max_left ..).trans (le_max_right ..)
  have bK : B≤K := (le_max_right ..).trans (le_max_right ..)
  have pos : 0<k := zero_lt_one.trans_le kp
  refine ⟨K,kp.trans kk,?_,fun i u => mono (f i u) fK (S.nn i _) (fun _ => ENNReal.toReal_nonneg),?_,S.output_le hd.le hd1 hP⟩
  · intro u v
    have un : 0≤retained d P u := ENNReal.toReal_nonneg
    have vn : 0≤retained d P v := ENNReal.toReal_nonneg
    exact ⟨(div_le_div_of_nonneg_left (mul_nonneg un vn) pos kk).trans (both u v).1,
      (both u v).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kk un) vn)⟩
  · intro i u
    letI : NeZero S.h := ⟨S.positive.ne'⟩
    let j := -i-(u.length:Fin S.h)
    have ctx : forwardContext S.reverse j u.reverse = backwardContext S i u := by
      funext v
      change mass (S.reverse.phases j) (u.reverse++v)=_
      rw [S.reverse_mass]
      simp only [List.length_append,List.length_reverse,Nat.cast_add,List.reverse_append,List.reverse_reverse,backwardContext]
      congr 2
      dsimp only [j]
      abel
    have p : mass (S.reverse.phases j) u.reverse = mass (S.phases i) u := by
      simpa only [forwardContext,backwardContext,List.append_nil,List.length_nil,Nat.cast_zero,sub_zero,
        List.reverse_nil,List.nil_append] using congrFun ctx []
    have q : retained d (reversed P) = (fun y => retained d P y.reverse) := by
      funext y
      simpa only [List.reverse_reverse] using retained_reverse hd.le hd1 P hP y.reverse
    have back := mono (b j u.reverse) bK (S.reverse.nn j _) (fun _ => ENNReal.toReal_nonneg)
    rwa [ctx,p,q] at back

/-- The ordinary stationary case uses the same law at every raw starting
site. It includes the conditional laws even when only one letter occurs. -/
theorem ordinary {P : Family} (hP : Stationary P) (g : ℕ) {c C : ℝ} (hc : 0<c) (hC : 0<C)
    (bounds : ProductBounds P g c C) {d : ℝ} (hd : 0<d) (hd1 : d<1) :
    ∃ K : ℝ, 1≤K ∧
      (∀ u v, retained d P u*retained d P v/K ≤ retained d P (u++v) ∧
        retained d P (u++v) ≤ K*retained d P u*retained d P v) ∧
      (∀ u, Dominated d K (mass P u) (fun v => mass P (u++v)) (retained d P)) ∧
      (∀ u, Dominated d K (mass P u) (fun v => mass P (v.reverse++u)) (fun y => retained d P y.reverse)) ∧
      (∀ (n : ℕ) (y : Word), outputMass d (1-d) (marginal P n) y ≤ retained d P y) := by
  let S := BDC.LemmaFour.singlePhase P hP g hc hC bounds
  obtain ⟨K,kp,hq,hf,hb,ho⟩ := lemma_two S hP hd hd1
  let i : Fin S.h := ⟨0,Nat.zero_lt_one⟩
  exact ⟨K,kp,hq,hf i,hb i,fun n y => by simpa [S,BDC.LemmaFour.singlePhase] using ho i n y⟩

end
end BDC.RetainedComplete
