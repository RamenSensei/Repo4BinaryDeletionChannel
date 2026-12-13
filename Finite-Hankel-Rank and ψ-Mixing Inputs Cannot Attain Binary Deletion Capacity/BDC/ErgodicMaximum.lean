import BDC.RateMixture
import BDC.ConditionalRank
import Mathlib.Analysis.Convex.KreinMilman

/-! Any nonempty capacity-maximizing stationary face contains a genuinely
ergodic path law. A finite two-way conditional split suffices. -/
namespace BDC.ErgodicMaximum
open BDC.PathLaw BDC.Cylinders BDC.Source BDC.Rate BDC.InvariantRank BDC.ConditionalRank
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section

private theorem matching_mass (P : Family) (μ : Measure Path) [IsProbabilityMeasure μ]
    (hm : ∀ n, Matches P n μ) (w : Word) : mass P w = μ.real (wordAtom w) := by
  have m := hm _ w.get
  simpa only [← wordAtom_ofFn,List.ofFn_get,marginal] using m.symm

private theorem cond_weight (μ : Measure Path) [IsProbabilityMeasure μ] {E : Set Path}
    (h : MeasurableSet E) (p : μ E ≠ 0) (w : Word) :
    let := cond_isProbabilityMeasure p
    μ.real E * mass (law (cond μ E)) w = μ.real (wordAtom w ∩ E) := by
  change (μ E).toReal * ((cond μ E) (wordAtom w)).toReal = _
  rw [cond_apply h,ENNReal.toReal_mul,ENNReal.toReal_inv,← mul_assoc,
    mul_inv_cancel₀ (show (μ E).toReal ≠ 0 from (measureReal_ne_zero_iff (measure_ne_top μ _)).mpr p),one_mul,inter_comm]
  rfl

private theorem cond_stationary (μ : Measure Path) [IsProbabilityMeasure μ] (pres : MeasurePreserving shift μ μ)
    {E : Set Path} (h : MeasurableSet E) (inv : shift ⁻¹' E = E) (p : μ E ≠ 0) :
    let := cond_isProbabilityMeasure p
    Stationary (law (cond μ E)) := by
  let := cond_isProbabilityMeasure p
  have r : MeasurePreserving shift (μ.restrict E) (μ.restrict E) := by
    simpa only [inv] using pres.restrict_preimage h
  exact stationary_law _ (r.smul_measure ((μ E)⁻¹))

private theorem rate_split {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (P A B : Family)
    (hp : Stationary P) (ha : Stationary A) (hb : Stationary B) {a b : ℝ}
    (pa : 0 < a) (pb : 0 < b) (tot : a+b=1)
    (mix : ∀ w, mass P w = a*mass A w + b*mass B w) (best : capacity d ≤ rate d P) :
    capacity d ≤ rate d A ∧ capacity d ≤ rate d B := by
  let Q : Bool → Family := fun i => if i then A else B
  let W : Bool → ℝ := fun i => if i then a else b
  have st (i : Bool) : Stationary (Q i) := by cases i <;> first | exact ha | exact hb
  have nn (i : Bool) : 0 ≤ W i := by cases i <;> first | exact pa.le | exact pb.le
  have eq (w : Word) : mass P w = ∑ i, W i * mass (Q i) w := by simpa [Q,W,Fintype.sum_bool,add_comm] using mix w
  have rr := RateMixture.rate_blend_le hd hd1 P hp Q st W nn eq
  simp only [W,Q,Fintype.sum_bool,if_true,if_false,Bool.false_eq_true] at rr
  have u := rate_le_capacity hd hd1 A ha
  have v := rate_le_capacity hd hd1 B hb
  have id : a*capacity d + b*capacity d = capacity d := by rw [←add_mul,tot,one_mul]
  constructor
  · by_contra! h
    linarith [mul_lt_mul_of_pos_left h pa,mul_le_mul_of_nonneg_left v pb.le]
  · by_contra! h
    linarith [mul_lt_mul_of_pos_left h pb,mul_le_mul_of_nonneg_left u pa.le]

/-- From attainment by any stationary input at the actual deletion parameter,
obtain an attaining stationary source and its ergodic path measure. -/
theorem exists_ergodic {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (exists_max : ∃ P : Family, Stationary P ∧ rate d P = capacity d) :
    ∃ (P : Family) (μ : ProbabilityMeasure Path), Stationary P ∧ rate d P = capacity d ∧
      (∀ n, Matches P n μ) ∧ Ergodic shift μ := by
  classical
  let X := {P : Family | Stationary P}
  let : CompactSpace X := isCompact_iff_compactSpace.mp stationary_closed.isCompact
  let A := {x : X | capacity d ≤ rate d x.val}
  let emb := fun x : X => mass x.val
  let K := emb '' A
  have usc : UpperSemicontinuous (X.domRestrict (rate d)) := upperSemicontinuousOn_iff_restrict.mpr (rate_usc hd hd1)
  have closed : IsClosed A := usc.isClosed_preimage (capacity d)
  have cont : Continuous emb := continuous_pi fun w => continuous_subtype_val.comp ((continuous_apply w).comp continuous_subtype_val)
  have compact : IsCompact K := closed.isCompact.image cont
  obtain ⟨P₀,st₀,opt₀⟩ := exists_max
  have non : K.Nonempty := ⟨mass P₀,⟨⟨P₀,st₀⟩,opt₀.ge,rfl⟩⟩
  obtain ⟨x,xe⟩ := compact.extremePoints_nonempty non
  obtain ⟨p,hp,rfl⟩ := xe.1
  let P := p.val
  have st : Stationary P := p.property
  have best : capacity d ≤ rate d P := hp
  obtain ⟨μ,hm⟩ := exists_path_law P st
  let M := (μ : Measure Path)
  have pres := measurePreserving_shift P st M hm
  refine ⟨P,μ,st,le_antisymm (rate_le_capacity hd hd1 P st) best,hm,pres,⟨?_⟩⟩
  intro E hE inv
  rw [eventuallyConst_set']
  by_contra! pos
  simp only [ae_eq_empty,ae_eq_univ] at pos
  have ip := pos.1
  have jp := pos.2
  change M E ≠ 0 at ip
  change M Eᶜ ≠ 0 at jp
  let := cond_isProbabilityMeasure ip
  let := cond_isProbabilityMeasure jp
  let U := law (cond M E)
  let V := law (cond M Eᶜ)
  let a := M.real E
  let b := M.real Eᶜ
  have hU : Stationary U := cond_stationary M pres hE inv ip
  have hV : Stationary V := cond_stationary M pres hE.compl (by rw [preimage_compl,inv]) jp
  have pa : 0 < a := lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff (measure_ne_top M _)).mpr ip).symm
  have pb : 0 < b := lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff (measure_ne_top M _)).mpr jp).symm
  have tot : a+b=1 := by simpa [a,b] using measureReal_add_measureReal_compl (μ:=M) hE
  have mix (w : Word) : mass P w = a*mass U w + b*mass V w := by
    rw [matching_mass P M hm,show a*mass U w = _ from cond_weight M hE ip w,
      show b*mass V w = _ from cond_weight M hE.compl jp w]
    exact (measureReal_inter_add_sdiff (μ:=M) (s:=wordAtom w) hE).symm
  have br := rate_split hd hd1 P U V st hU hV pa pb tot mix best
  have u : mass U ∈ K := ⟨⟨U,hU⟩,br.1,rfl⟩
  have v : mass V ∈ K := ⟨⟨V,hV⟩,br.2,rfl⟩
  have segment : emb p ∈ openSegment ℝ (mass U) (mass V) :=
    ⟨a,b,pa,pb,tot,funext (fun w => (mix w).symm)⟩
  obtain ⟨eu,ev⟩ := (mem_extremePoints.mp xe).2 _ u _ v segment
  have eq : cond M E = cond M Eᶜ := by
    apply ext_path
    intro n x
    have e := congrFun (eu.trans ev.symm) (List.ofFn x)
    simpa only [U,V,law,mass,wordAtom_ofFn] using e
  have e := congrArg (fun η : Measure Path => η E) eq
  simp only [cond_apply_self ip (measure_ne_top M _),cond_apply hE.compl,compl_inter_self,measure_empty,mul_zero] at e
  exact one_ne_zero e

end
end BDC.ErgodicMaximum
