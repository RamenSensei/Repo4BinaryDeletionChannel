import BDC.RankApprox
import BDC.NumeralCapacity
import BDC.RetainedComplete
import BDC.SignedCutEntropy
import BDC.PhaseInformation
import BDC.RateMixture
import BDC.SegmentedRows

/-! Explicit statements for the corrected manuscripts. All rates, rows, cuts
and cylinder probabilities use the unmarked deletion channel. -/
namespace BDC.Corrections
open BDC.Cylinders BDC.Source BDC.Information BDC.Rate BDC.Subadditivity BDC.RowSplit
open BDC.ShiftAverage BDC.Sliding BDC.CyclicGeometry BDC.Thinning
open Finset Filter
open scoped BigOperators Topology
noncomputable section

/-- Aligned concatenation of independent blocks of an arbitrary prescribed law. -/
def alignedBlocks {m : ℕ} (p : InputLaw m) (hm : 0<m) : Family := by
  cases m with
  | zero => exact False.elim (Nat.lt_irrefl _ hm)
  | succ n => exact BlockSource.source p

theorem aligned_consistent {m : ℕ} (p : InputLaw m) (hm : 0<m) : OneSided (mass (alignedBlocks p hm)) := by
  cases m with
  | zero => omega
  | succ n => exact BlockSource.consistent p

theorem aligned_iid {m : ℕ} (p : InputLaw m) (hm : 0<m) (x : Raw m) (w : Word) :
    mass (alignedBlocks p hm) (List.ofFn x++w)=p.val x*mass (alignedBlocks p hm) w := by
  cases m with
  | zero => omega
  | succ n => exact BlockSource.block_prefix p x w

/-- The uniform phase is chosen by averaging precisely the first m raw
shifts of the iid-block source, including its original aligned phase. -/
def blockStationary {m : ℕ} (p : InputLaw m) (hm : 0<m) : Family :=
  averaged m hm (mass (alignedBlocks p hm)) (aligned_consistent p hm)

theorem block_phase (m : ℕ) (p : InputLaw m) (hm : 0<m) (w : Word) :
    mass (blockStationary p hm) w=(∑ j ∈ range m,shiftBy j (mass (alignedBlocks p hm)) w)/m :=
  average_apply .. 

private theorem periodic {m : ℕ} (p : InputLaw m) (hm : 0<m) :
    shiftBy m (mass (alignedBlocks p hm))=mass (alignedBlocks p hm) := by
  funext w
  rw [←shift_prefix];simp only [aligned_iid,←Finset.sum_mul,p.property.2,one_mul]

theorem stationary_block {m : ℕ} (p : InputLaw m) (hm : 0<m) : Stationary (blockStationary p hm) := by
  let f := mass (alignedBlocks p hm)
  have one := average_oneSided m hm f (aligned_consistent p hm)
  refine ⟨one.1,fun w=>?_,one.2.2⟩
  have eq := shift_defect_identity m f w
  rw [show shiftBy m f=f from periodic p hm,sub_self,zero_div,sub_eq_zero] at eq
  exact eq.symm

private theorem average_cycles {m : ℕ} (p : InputLaw m) (hm : 0<m) (k : ℕ) (hk : 0<k) :
    averaged (k*m) (Nat.mul_pos hk hm) (mass (alignedBlocks p hm)) (aligned_consistent p hm)=blockStationary p hm := by
  let f := mass (alignedBlocks p hm)
  have period (j : ℕ) : shiftBy (j*m) f=f := by
    induction j with
    | zero => simp [shiftBy]
    | succ j ih => rw [Nat.succ_mul,←shift_add,ih];exact periodic p hm
  funext w;apply Subtype.ext
  change averageOp (k*m) f w=averageOp m f w
  rw [average_apply,average_apply]
  have sums (j : ℕ) : ∑ t ∈ range (j*m),shiftBy t f w=(j:ℝ)*∑ t ∈ range m,shiftBy t f w := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,sum_range_add,ih]
      simp only [←shift_add,period,Nat.cast_succ,add_mul,one_mul]
  rw [sums,Nat.cast_mul]
  field_simp [(Nat.cast_ne_zero.mpr hk.ne' : (k:ℝ)≠0),(Nat.cast_ne_zero.mpr hm.ne' : (m:ℝ)≠0)]

theorem block_stationary_lower {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {m : ℕ} (p : InputLaw m) (hm : 0<m) :
    (mutualInfoBits d (1-d) p.val - IndependentBlocks.cost d (1-d) m)/m ≤ rate d (blockStationary p hm) := by
  let A := alignedBlocks p hm
  let Q := blockStationary p hm
  let b := mutualInfoBits d (1-d) p.val - IndependentBlocks.cost d (1-d) m
  have mp : (0:ℝ)<m := Nat.cast_pos.mpr hm
  have repeated (k : ℕ) : k*b≤blockInfo d A (k*m) := by
    cases m with
    | zero => omega
    | succ n => exact BlockSource.repeated_info hd hd1 p k
  have grow : Tendsto (fun k : ℕ => k*m) atTop atTop := by
    apply tendsto_atTop.mpr;intro l
    filter_upwards [eventually_ge_atTop l] with k kl
    exact kl.trans (Nat.le_mul_of_pos_right _ hm)
  change b/m ≤ ⨅ j : ℕ, blockInfo d Q (j+1)/(j+1:ℝ)
  apply le_ciInf;intro j
  let t:=j+1
  have edge := (tendsto_const_div_atTop_nhds_zero_nat (2*(t:ℝ)*blockCapacity d 1)).comp grow
  have lim := edge.add_const (blockInfo d Q t/t)
  rw [zero_add] at lim
  rw [←Nat.cast_add_one]
  change b/m ≤ blockInfo d Q t/t
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop (0:ℕ),grow.eventually_ge_atTop t] with k hk ht
  have kp : (0:ℝ)<k := Nat.cast_pos.mpr hk
  have rep : b/m ≤ blockInfo d A (k*m)/(k*m:ℕ) := by
    rw [Nat.cast_mul,le_div_iff₀ (mul_pos kp mp)]
    calc b/m*((k:ℝ)*m)=k*b := by field_simp
         _ ≤ _ := repeated k
  have tiles := tiling_bound hd hd1 A (aligned_consistent p hm) (k*m) t (Nat.mul_pos hk hm) (Nat.succ_pos j) ht
  rw [show averaged (k*m) _ (mass A) _=Q from average_cycles p hm k hk] at tiles
  exact rep.trans tiles

/-- Any candidate block whose improvement pays the full entropy of its
hidden binomial length gives a strictly better stationary source. -/
theorem strict_stationary_improvement {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {m : ℕ} (p : InputLaw m)
    (hm : 0<m) (P : Family) (h : m*rate d P + IndependentBlocks.cost d (1-d) m < mutualInfoBits d (1-d) p.val) :
    Stationary (blockStationary p hm) ∧ rate d P < rate d (blockStationary p hm) := by
  refine ⟨stationary_block p hm,lt_of_lt_of_le ((lt_div_iff₀ (Nat.cast_pos.mpr hm)).mpr ?_) (block_stationary_lower hd hd1 p hm)⟩
  linarith

/-- Exact rate formula for any finite mixture of stationary binary processes. -/
theorem finite_mixture_rate {I : Type} [Fintype I] {d : ℝ} (hd : 0≤d) (hd1 : d≤1)
    (P : Family) (hp : Stationary P) (Q : I→Family) (hq : ∀ i,Stationary (Q i))
    (w : I→ℝ) (wn : ∀ i,0≤w i) (wt : ∑ i,w i=1)
    (mix : ∀ u,mass P u=∑ i,w i*mass (Q i) u) : rate d P=∑ i,w i*rate d (Q i) := by
  refine le_antisymm (RateMixture.rate_blend_le hd hd1 P hp Q hq w wn mix) ?_
  have lim := tendsto_finsetSum univ fun i _=>(blockInfo_tends_rate hd hd1 (Q i) (hq i)).const_mul (w i)
  apply le_of_tendsto_of_tendsto' lim (blockInfo_tends_rate hd hd1 P hp);intro n
  have hi := info_concave hd hd1 n w wn wt (fun i=>marginal (Q i) n) (fun i=>marginal_nonneg _ _)
  have eq : marginal P n=(fun x=>∑ i,w i*marginal (Q i) n x) := funext fun x=>mix (List.ofFn x)
  rw [←eq] at hi
  simpa only [blockInfo,←mul_div_assoc,←Finset.sum_div] using div_le_div_of_nonneg_right hi (Nat.cast_nonneg n)

open BDC.RetainedComplete BDC.FiniteMixing
open scoped ENNReal

/-- All short words have uniformly positive retained mass in the two-letter case. -/
theorem short_word_minimum {P : Family} (S : System P) (hP : Stationary P) {d : ℝ} (hd : 0<d) (hd1 : d<1)
    (letters : ∀ b : Bool, 0<mass P [b]) (g : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ w : Word, w.length≤g → c≤retained d P w := by
  let : Nonempty (Out g) := ⟨encode g []⟩
  let f (y : Out g) := retained d P (word g y)
  refine ⟨Finset.univ.inf' Finset.univ_nonempty f,
    (Finset.lt_inf'_iff _).mpr (fun y _=> S.retained_positive hd hd1 hP letters (word g y)),?_⟩
  intro w h
  have cmp := Finset.inf'_le f (Finset.mem_univ (encode g w))
  simpa only [f,word_encode g w h] using cmp

/-- On a one-symbol source every retained cylinder has its Dirac mass. -/
theorem unary_retained {P : Family} (S : System P) (hP : Stationary P) {d : ℝ}
    (hd : 0≤d) (hd1 : d<1) {b : Bool} (z : mass P [b]=0) (w : Word) :
    retained d P w = if b∈w then 0 else 1 := by
  let δ := ENNReal.ofReal d
  have d1 : δ<1 := by simpa [δ] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd).mpr hd1
  have letter (a : Bool) : retained d P [a]=mass P [a] := by
    change (read δ [a] (raw P)).toReal=_
    rw [one_letter _ d1 _ (raw_left P hP)]
    exact ENNReal.toReal_ofReal (P [a]).property.1
  induction w with
  | nil => change (ENNReal.ofReal (mass P [])).toReal=1;rw [hP.1];norm_num
  | cons a w ih =>
    rw [show a::w=[a]++w from rfl,RetainedUnary.retained_factors S hP z,letter,(RetainedUnary.raw_unary S hP z).1,ih]
    by_cases ha : b=a <;> by_cases hw : b∈w <;> simp [ha,hw]

private theorem unary_forward {P : Family} (S : System P) (hP : Stationary P)
    {d : ℝ} (hd : 0≤d) (hd1 : d<1) {b : Bool} (z : mass P [b]=0)
    (i : Fin S.h) (u : Word) :
    Dominated d 1 (mass (S.phases i) u) (forwardContext S i u) (retained d P) := by
  let δ := ENNReal.ofReal d
  have d1 : δ<1 := by simpa [δ] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd).mpr hd1
  let f (v : Word) := S.F i (u++v)
  let Q := fun v=>read δ v (raw P)
  have factor : f=(fun v=>S.F i u*raw P v) := funext ((RetainedUnary.factor S hP z).2 i u)
  intro y o
  let H := exactSum o (fun t=>read δ (t++y) f)
  have ex : H=S.F i u*Q y := by
    dsimp only [H];rw [factor]
    simp only [read_smul]
    exact (exactSum_smul ..).trans (congrArg (S.F i u*·) (exactSum_left o Q (read_left δ d1 _ (raw_left P hP)) y))
  have fe : Q y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (read_le_empty δ d1 _ (raw_right P hP) y)
  have hfe : H≠⊤ := ex ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top fe
  have eq : H.toReal=1*mass (S.phases i) u*retained d P y := by
    rw [ex,ENNReal.toReal_mul,one_mul];change (ENNReal.ofReal (mass (S.phases i) u)).toReal*_=_
    rw [ENNReal.toReal_ofReal (S.nn i u)];rfl
  refine ⟨eq.le,fun n=>?_⟩
  have finite : ENNReal.ofReal (offsetMass d (S.phases i) u n o y) ≤ H := by
    rw [offsetMass_eq hd hd1.le]
    apply exactSum_mono
    intro t
    apply prefixWindow_le_read δ d1.le n f _ (t++y)
    intro w
    simpa only [f,←List.append_assoc] using S.right i (u++w)
  have nn : 0 ≤ offsetMass d (S.phases i) u n o y := Finset.sum_nonneg fun x _ =>
    mul_nonneg (S.nn i _) (Channel.expect_nonneg _ _ hd (sub_nonneg.mpr hd1.le) _ _
      (fun z => by unfold markedAt;split <;> norm_num))
  have small := ENNReal.toReal_mono hfe finite
  rw [ENNReal.toReal_ofReal nn] at small
  exact small.trans_eq eq

/-- The comparison constant is exactly one for products and for both
exterior directions, at every offset, including finite truncations. -/
theorem unary_comparison {P : Family} (S : System P) (hP : Stationary P) {d : ℝ}
    (hd : 0≤d) (hd1 : d<1) {b : Bool} (z : mass P [b]=0) :
    (∀ w, retained d P w = if b∈w then 0 else 1) ∧
    (∀ u v,retained d P (u++v)=retained d P u*retained d P v) ∧
    (∀ i u,Dominated d 1 (mass (S.phases i) u) (forwardContext S i u) (retained d P)) ∧
    (∀ i u,Dominated d 1 (mass (S.phases i) u) (backwardContext S i u) (fun y=>retained d P y.reverse)) := by
  refine ⟨unary_retained S hP hd hd1 z,RetainedUnary.retained_factors S hP z d,unary_forward S hP hd hd1 z,?_⟩
  intro i u
  have ctx : backwardContext S i u=forwardContext S i u := by
    funext v
    simp [backwardContext,forwardContext,(RetainedUnary.raw_unary S hP z).2,or_comm]
  have rev : (fun y : Word=>retained d P y.reverse)=retained d P := by
    funext y;simp [unary_retained S hP hd hd1 z]
  rw [ctx,rev]
  exact unary_forward S hP hd hd1 z i u

/-- The corrected localization hypothesis includes the cyclic comparison
inequalities. The estimator and the signed error use the original experiment. -/
theorem cut_localization {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family)
    (hP : Stationary P) (comparison : Claims.CyclicComparison P) (positive : 0<rate d P) :
    ∃ S : System P, ∃ B b : ℝ, 0<B ∧ 0<b ∧ ∀ right : Bool, ∃ A : ℕ, 0<A ∧
      let dec := if right then Bidirectional.rightDecoder hd1.le P A else Estimator.estimate d hd1.le P A
      Bidirectional.Tail S d right dec B b ∧
      SignedCutEntropy.EquationSix S d right dec (Real.log 3 / Real.log 2 + B / (1-Real.exp (-b))) := by
  obtain ⟨S⟩ := system_exists P comparison
  exact ⟨S,SignedCutEntropy.localization hd hd1 S hP positive⟩

theorem ordinary_cut_localization {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family)
    (hP : Stationary P) (positive : 0<rate d P) (g : ℕ) {c C : ℝ}
    (hc : 0<c) (hC : 0<C) (bounds : ProductBounds P g c C) :
    let S:=LemmaFour.singlePhase P hP g hc hC bounds
    ∃ B b : ℝ, 0<B ∧ 0<b ∧ ∀ right : Bool, ∃ A : ℕ, 0<A ∧
      let dec := if right then Bidirectional.rightDecoder hd1.le P A else Estimator.estimate d hd1.le P A
      Bidirectional.Tail S d right dec B b ∧
      SignedCutEntropy.EquationSix S d right dec (Real.log 3 / Real.log 2 + B / (1-Real.exp (-b))) :=
  SignedCutEntropy.localization hd hd1 _ hP positive

/-- For a fixed raw word with arbitrary prescribed segments, the actual
unmarked row and its cumulative output cuts give the exact entropy identity. -/
theorem segmented_row_entropy (d : Set.Icc (0:ℝ) 1) (xs : List Word) :
    (xs.map (fun x=>rowEntropy d.val (1-d.val) x.get)).sum=SegmentedRows.joint d.val (1-d.val) xs ∧
    SegmentedRows.joint d.val (1-d.val) xs=rowEntropy d.val (1-d.val) (SegmentedRows.fixed xs)+SegmentedRows.hidden d.val (1-d.val) xs :=
  SegmentedRows.segmented_row_entropy (by ring) xs

theorem unary_finite_output {P : Family} (S : System P) (hP : Stationary P) {d : ℝ}
    (hd : 0≤d) (hd1 : d<1) {b : Bool} (z : mass P [b]=0) (i : Fin S.h) (n : ℕ) (y : Word) :
    outputMass d (1-d) (marginal (S.phases i) n) y ≤ retained d P y := by
  obtain ⟨parent,phase⟩ := RetainedUnary.raw_unary S hP z
  have eq : marginal (S.phases i) n=marginal P n := funext fun x=>(phase i (List.ofFn x)).trans (parent (List.ofFn x)).symm
  rw [eq];exact outputMass_le_retained hd hd1.le P hP n y hd1

/-- The signed right estimate preserves the magnitude of the reverse error.
The clamp into legal cut indices can only decrease this magnitude. -/
theorem reversed_signed_cut (s : MaskWindow.Sites) (t guess : ℕ) :
    let n:=(MaskWindow.trace s).length
    let c:=MaskWindow.cnt s t
    let right:=MaskWindow.cnt s.reverse (s.length-t)
    let signed:=(n:ℤ)-guess
    |signed-(c:ℤ)|=|(guess:ℤ)-right| ∧
    |((min t (n-guess):ℕ):ℤ)-c|≤|signed-(c:ℤ)| := by
  dsimp only
  have count : MaskWindow.cnt s.reverse (s.length-t) + MaskWindow.cnt s t = (MaskWindow.trace s).length := by
    have split := congrArg List.length (MaskWindow.trace_append (s.take t) (s.drop t))
    simp only [List.take_append_drop,List.length_append] at split
    rw [MaskWindow.cnt,List.take_reverse,show s.length-(s.length-t) = min t s.length by omega,← List.drop_eq_drop_min]
    simp only [MaskWindow.trace,List.filterMap_reverse,List.length_reverse,MaskWindow.cnt] at *;omega
  have hc := MaskWindow.count_le s t
  constructor
  · rw [show ((MaskWindow.trace s).length:ℤ)-guess-MaskWindow.cnt s t =
      -((guess:ℤ)-MaskWindow.cnt s.reverse (s.length-t)) by omega,abs_neg]
  · rw [abs_le]
    have upper := le_abs_self (((MaskWindow.trace s).length:ℤ)-guess-MaskWindow.cnt s t)
    have lower := neg_abs_le (((MaskWindow.trace s).length:ℤ)-guess-MaskWindow.cnt s t)
    constructor <;> omega

/-- The hidden length alphabet has exactly m+1 possible counts. -/
theorem seam_entropy_upper {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (m : ℕ) :
    IndependentBlocks.cost d (1-d) m ≤ bits (m+1:ℝ) := by
  have tot := NumeralCapacity.bin_total (1-d) m
  rw [sub_sub_cancel] at tot
  have nn (k : Fin (m+1)) : 0≤Channel.binMass d (1-d) m k.val :=
    AntiConcentration.atom_nonneg d (1-d) hd (sub_nonneg.mpr hd1) m k.val
  simpa only [IndependentBlocks.cost,Fintype.card_fin,Nat.cast_succ] using NumeralCapacity.entropy_card _ nn tot

end
end BDC.Corrections
