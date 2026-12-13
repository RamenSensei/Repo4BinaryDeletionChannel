import BDC.PatchPlan
import BDC.IntervalEntropy
import BDC.SeamBound

/-! TIT VI.C, deterministic score comparison along the realized padded edits.
The only posterior charges are those of the original full deletion row. -/
namespace BDC.PatchScore
open BDC.Channel BDC.Information BDC.RowSplit BDC.RawGrid BDC.Patches BDC.IntervalEntropy BDC.Source BDC.Thinning
open BDC.Cylinders (Stationary Family mass)
open scoped BigOperators
noncomputable section

theorem score_H (d r : ℝ) (Q : Word → ℝ) (x : Word) :
    rowScore d r Q x = crossEntropy d r Q x - H d r x := by
  simpa only [←H_ofFn,List.ofFn_get] using rowScore_as_entropy d r Q x.get

theorem split {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (Q : Word → ℝ) (hQ : ∀ w,0<Q w)
    (K : ℝ) (hk : 0<K) (prod : ∀ u v, Q u*Q v/K ≤ Q (u++v) ∧ Q (u++v) ≤ K*Q u*Q v)
    (u v : Word) :
    let S := rowScore d (1-d) Q
    S u + S v - bits K ≤ S (u++v) ∧
    S (u++v) ≤ S u + S v + bits K + cutCost d (u++v) u.length := by
  dsimp only
  have dr := rowScore_split_drift hd (sub_nonneg.mpr hd1) (by ring) Q hQ K hk prod u.get v.get
  simp only [List.ofFn_fin_append,List.ofFn_get] at dr
  have cut : BDC.Localization.conditionalCutEntropy (seamTable d (1-d) u.get v.get) (u.length+1) =
      cutCost d (u++v) u.length := by unfold cutCost; rw [List.take_left,List.drop_left]
  rw [cut] at dr
  obtain ⟨hl,hu⟩ := abs_le.mp dr
  have hn := cut_nonneg hd hd1 u v
  constructor <;> linarith

/-- Uniform two-sided price of arbitrary padding by two fixed-length raw
words, independent of both the core and its probability under P. -/
theorem padding {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (Q : Word → ℝ) (hQ : ∀ w,0<Q w)
    (K : ℝ) (hk : 0<K) (prod : ∀ u v, Q u*Q v/K ≤ Q (u++v) ∧ Q (u++v) ≤ K*Q u*Q v)
    (L : ℕ) :
    ∃ B : ℝ, ∀ p J q : Word, p.length=L → q.length=L →
      |rowScore d (1-d) Q (p++J++q)-rowScore d (1-d) Q J| ≤ B := by
  let S := rowScore d (1-d) Q
  let T := crossEntropy d (1-d) Q
  let M := ∑ x : Raw L, (|S (List.ofFn x)| + |T (List.ofFn x)|)
  have short (p : Word) (len : p.length=L) : -M ≤ S p ∧ T p ≤ M := by
    subst L
    have hh := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun x : Raw p.length => |S (List.ofFn x)| + |T (List.ofFn x)|)
      (fun x _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ p.get)
    rw [List.ofFn_get] at hh
    change _ ≤ M at hh
    constructor <;> linarith [neg_abs_le (S p),le_abs_self (T p),abs_nonneg (T p),abs_nonneg (S p)]
  refine ⟨2*M+2*bits K,?_⟩
  intro p J q hp hq
  have lo1 := (split hd hd1 Q hQ K hk prod p J).1
  have lo2 := (split hd hd1 Q hQ K hk prod (p++J) q).1
  have hi1 := (abs_le.mp (abs_cross_append hd (sub_nonneg.mpr hd1) (by ring) Q hQ K hk prod p J)).2
  have hi2 := (abs_le.mp (abs_cross_append hd (sub_nonneg.mpr hd1) (by ring) Q hQ K hk prod (p++J) q)).2
  have ent1 := (row_growth hd (sub_nonneg.mpr hd1) (by ring) p J).2.1
  have ent2 := (row_growth hd (sub_nonneg.mpr hd1) (by ring) (p++J) q).1
  have ap := short p hp
  have aq := short q hq
  dsimp only [S,T] at ap aq lo1 lo2
  apply abs_le.mpr
  constructor
  · linarith
  · rw [score_H,score_H]; linarith

/-- An arbitrary sparse plan pays at most four reference-boundary charges
and two padding charges per actual edit. Old cut indices are always measured
in the fixed full row consisting of the prior followed by the old word. -/
theorem compare {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (Q : Word → ℝ) (hQ : ∀ w,0<Q w)
    (K : ℝ) (hk : 0<K) (prod : ∀ u v, Q u*Q v/K ≤ Q (u++v) ∧ Q (u++v) ≤ K*Q u*Q v)
    (L : ℕ) {B : ℝ} (pad : ∀ p J q : Word, p.length=L → q.length=L →
      |rowScore d (1-d) Q (p++J++q)-rowScore d (1-d) Q J| ≤ B)
    (J V : Word) {a : ℕ} {u v : Word} {moves : List ℕ} (plan : Plan L J V a u v moves)
    (pref : Word) (len : pref.length=a) :
    let S := rowScore d (1-d) Q
    let A := 4*bits K+2*B
    let w := J.length+2*L
    S u + (moves.map (fun i => S V - S J - A - (cutCost d (pref++u) i + cutCost d (pref++u) (i+w)))).sum ≤ S v := by
  dsimp only
  induction plan generalizing pref with
  | done a tail => simp
  | @patch a gap p q h t u v moves hp hq hh ht next ih =>
    let e := p++J++q
    let f := h++V++t
    let prior := (pref++gap)++e
    let full := pref++(gap++(e++u))
    let i := a+gap.length
    let w := J.length+2*L
    have el : e.length = w := by simp [e,w,hp,hq]; omega
    have pi : (pref++gap).length=i := by simp [len,i]
    have pe : prior.length=i+w := by simp only [prior,List.length_append,el,len,i]
    have aft := ih prior pe
    have whole : prior++u=full := by simp [prior,full,List.append_assoc]
    rw [whole] at aft
    have c1 := cut_in_context hd hd1 pref gap (e++u) []
    have c2 := cut_in_context hd hd1 (pref++gap) e u []
    simp only [List.append_nil,pi] at c1 c2
    have ct1 : cutCost d (gap++(e++u)) gap.length ≤ cutCost d full i := by
      simpa only [full,List.append_assoc] using c1
    have ct2 : cutCost d (e++u) e.length ≤ cutCost d full (i+w) := by
      rw [←pe]
      simpa only [full,prior,List.append_assoc] using c2
    have o1 := (split hd hd1 Q hQ K hk prod gap (e++u)).2
    have o2 := (split hd hd1 Q hQ K hk prod e u).2
    have nn1 := (split hd hd1 Q hQ K hk prod gap (f++v)).1
    have nn2 := (split hd hd1 Q hQ K hk prod f v).1
    have po := (abs_le.mp (pad p J q hp hq)).2
    have pn := (abs_le.mp (pad h V t hh ht)).1
    change rowScore d (1-d) Q e - _ ≤ _ at po
    change _ ≤ rowScore d (1-d) Q f - _ at pn
    change rowScore d (1-d) Q (gap++(e++u)) +
      ((i::moves).map (fun j => _ - _ - (4*bits K+2*B) - (cutCost d full j+cutCost d full (j+w)))).sum ≤
      rowScore d (1-d) Q (gap++(f++v))
    simp only [List.map_cons,List.sum_cons]
    linarith only [o1,o2,nn1,nn2,po,pn,ct1,ct2,aft]

/-- The outstanding probabilistic estimate is explicitly about the two
old, full-row cuts at a supported buffered core. -/
def OldBound (d : ℝ) (P : Family) (L : ℕ) (D : ℝ) : Prop :=
  ∀ n a b (J : Word), n = a+L+J.length+L+b → 0 < mass P J →
    ∑ x ∈ event P n a L J, BDC.SupportEdit.ref P n x * (cutCost d (List.ofFn x.val) a +
      cutCost d (List.ofFn x.val) (a+(J.length+2*L))) ≤ D*mass P J

/-- All pathwise hypotheses of the raw-grid reduction are discharged for
the actual stationary retained reference. The constant A works for every
supported pair, including arbitrarily rare pairs. -/
theorem row_estimates {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (P : Family) (hP : Stationary P)
    (g : ℕ) {c C : ℝ} (hc : 0<c) (hC : 0<C) (bounds : ProductBounds P g c C)
    (letters : ∀ b : Bool, 0 < mass P [b]) {D : ℝ} (old : OldBound d P g D) :
    ∃ A : ℝ, RowEstimates d P g A D := by
  let Q := retained d P
  obtain ⟨l,U,hl,hU,hprod⟩ := retained_product hd hd1 P hP g hc hC bounds letters
  let K := max 1 (max U l⁻¹)
  have hk : 0 < K := zero_lt_one.trans_le (le_max_left ..)
  have prod (u v : Word) : Q u*Q v/K ≤ Q (u++v) ∧ Q (u++v) ≤ K*Q u*Q v := by
    have pr := hprod u v
    have un : 0 ≤ Q u := ENNReal.toReal_nonneg
    have vn : 0 ≤ Q v := ENNReal.toReal_nonneg
    have lk : l⁻¹ ≤ K := (le_max_right ..).trans (le_max_right ..)
    have uk : U ≤ K := (le_max_left ..).trans (le_max_right ..)
    have lK : 1 ≤ l*K := by simpa [hl.ne'] using mul_le_mul_of_nonneg_left lk hl.le
    constructor
    · apply (div_le_iff₀ hk).mpr
      have hh := mul_le_mul_of_nonneg_right pr.1 hk.le
      change l * Q u * Q v*K ≤ Q (u++v)*K at hh
      nlinarith [mul_le_mul_of_nonneg_right lK (mul_nonneg un vn)]
    · exact pr.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right uk un) vn)
  have hQ := BDC.ScoreGain.retained_positive hd hd1 P hP g hc hC bounds letters
  obtain ⟨B,hB⟩ := padding hd.le hd1.le Q hQ K hk prod g
  refine ⟨4*bits K+2*B,?_,old⟩
  intro J V len _ _ _ k
  dsimp only
  intro x z moved h
  have realplan := realized P k g J V len h
  have cmp := compare hd.le hd1.le Q hQ K hk prod g hB J V realplan [] rfl
  simpa only [Q,List.nil_append,List.map_map,Function.comp_def,oldCost] using cmp

/-- The ordinary strict-exclusion theorem now depends only on positive
capacity and the rare-core posterior estimate. All grid and rate steps,
and the unconditional seam estimate, are proved. -/
theorem product_of_old_bound
    (positive : ∀ d : ℝ, 0 < d → d < 1 → 0 < BDC.Rate.capacity d)
    (old : ∀ d : ℝ, 0 < d → d < 1 → ∀ P : Family, Stationary P → 0 < BDC.Rate.rate d P →
      ∀ g c C, 0 < c → c ≤ 1 → 1 ≤ C → ProductBounds P g c C →
      (∀ b : Bool, 0 < mass P [b]) → ∃ D : ℝ, OldBound d P g D) :
    BDC.Claims.ProductNonattainment := by
  apply BDC.Variational.product_of_geometry positive
  intro d hd hd1 P hP hr g c C hc hcc hb
  have hC := hc.trans_le hcc
  have base := hb g le_rfl [] []
  have empty : joint P g [] [] = 1 := by
    simpa [joint,marginal] using marginal_total P hP g
  rw [hP.1,empty] at base
  simp only [mul_one] at base
  have letters (b : Bool) : 0 < mass P [b] := by
    by_contra! h
    have z := BDC.Variational.unary_rate hd.le hd1.le P hP b (le_antisymm h (P _).property.1)
    linarith
  obtain ⟨H,hH,hseam⟩ := BDC.SeamBound.uniform_seam hd hd1 P hP g hc base.1 base.2 hb letters hr
  obtain ⟨D,hOld⟩ := old d hd hd1 P hP hr g c C hc base.1 base.2 hb letters
  obtain ⟨A,hRows⟩ := row_estimates hd hd1 P hP g hc hC hb letters hOld
  exact geometry_of_rows P hP g hc hC hb hH hseam hRows

end
end BDC.PatchScore
