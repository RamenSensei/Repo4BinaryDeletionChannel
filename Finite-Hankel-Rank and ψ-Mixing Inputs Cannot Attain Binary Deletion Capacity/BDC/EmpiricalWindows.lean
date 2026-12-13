import BDC.PathJoint
import BDC.Edits
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Prod

/-! Simultaneous empirical averages in a central raw window of two independent
copies. The gap hypothesis is used only to compare a separated pair of
windows to a genuinely independent pair of windows. -/
namespace BDC.EmpiricalWindows
open BDC.PathLaw BDC.Cylinders BDC.Source BDC.Information BDC.InvariantRank BDC.ConditionalRank
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators Topology
noncomputable section

def window {w L : ℕ} (t : Fin L) (x : Raw (L+w)) : Raw w :=
  fun j => x ⟨t.val+j.val, by omega⟩

def pairAverage {w : ℕ} (f : Raw w → Raw w → ℝ) (L : ℕ) (x y : Raw (L+w)) : ℝ :=
  (∑ t : Fin L, f (window t x) (window t y)) / L

def singleAverage {w : ℕ} (f : Raw w → ℝ) (L : ℕ) (x : Raw (L+w)) : ℝ :=
  (∑ t : Fin L, f (window t x)) / L

private theorem birkhoff_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α → α} (hp : MeasurePreserving T μ μ) {f : α → ℝ} (hf : MemLp f 2 μ) (L : ℕ) :
    let U := (Lp.compMeasurePreservingₗᵢ ℝ T hp (E := ℝ) (p := 2)).toContinuousLinearMap
    ⇑(birkhoffAverage ℝ U id L (hf.toLp f)) =ᵐ[μ] birkhoffAverage ℝ T f L := by
  intro U
  let X := hf.toLp f
  have step (k : ℕ) : ⇑(U^[k] X) =ᵐ[μ] (fun x => f (T^[k] x)) := by
    change ⇑((Lp.compMeasurePreserving (E:=ℝ) (p:=2) T hp)^[k] X) =ᵐ[μ] _
    rw [Lp.compMeasurePreserving_iterate]
    exact (Lp.coeFn_compMeasurePreserving X (hp.iterate k)).trans
      ((hp.iterate k).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  have allK := ae_all_iff.mpr step
  unfold birkhoffAverage birkhoffSum
  filter_upwards [Lp.coeFn_smul ((L:ℝ)⁻¹) (∑ k ∈ Finset.range L, U^[k] X),
    Lp.coeFn_finsetSum (Finset.range L) (fun k => U^[k] X),allK] with x h₁ h₂ h₃
  change _ = (L:ℝ)⁻¹ * ∑ k ∈ Finset.range L, f (T^[k] x)
  simpa only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,h₂,h₃,id_eq,X] using h₁

private theorem moving_L1 {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {T : α → α} (hp : MeasurePreserving T μ μ) {f : α → ℝ} (hf : MemLp f 2 μ) (k : ℕ → ℕ) :
    Tendsto (fun L => ∫ x, |birkhoffAverage ℝ T f L x - birkhoffAverage ℝ T f L (T^[k L] x)| ∂μ) atTop (𝓝 0) := by
  let U := (Lp.compMeasurePreservingₗᵢ ℝ T hp (E:=ℝ) (p:=2)).toContinuousLinearMap
  let X := hf.toLp f
  let A (L : ℕ) := birkhoffAverage ℝ U id L X
  let V := (U.eqLocus (1 : (Lp ℝ 2 μ) →L[ℝ] (Lp ℝ 2 μ))).orthogonalProjectionOnto X
  have iso : Isometry U := Lp.isometry_compMeasurePreserving hp
  have near : Tendsto A atTop (𝓝 (V:Lp ℝ 2 μ)) :=
    U.tendsto_birkhoffAverage_orthogonalProjection (U.opNorm_le_bound zero_le_one fun x => by simp [U]) X
  have fixed : IsFixedPt U (V:Lp ℝ 2 μ) := V.property
  have dn : Tendsto (fun L => 2 * dist (A L) (V:Lp ℝ 2 μ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul (near.dist (tendsto_const_nhds (x:=(V:Lp ℝ 2 μ))))
  apply squeeze_zero (fun L => integral_nonneg (fun _ => abs_nonneg _)) _ dn
  intro L
  let Y := A L - U^[k L] (A L)
  have ha := birkhoff_ae hp hf L
  change ⇑(A L) =ᵐ[μ] _ at ha
  have shift : ⇑(U^[k L] (A L)) =ᵐ[μ] (fun x => birkhoffAverage ℝ T f L (T^[k L] x)) := by
    change ⇑((Lp.compMeasurePreserving (E:=ℝ) (p:=2) T hp)^[k L] (A L)) =ᵐ[μ] _
    rw [Lp.compMeasurePreserving_iterate]
    exact (Lp.coeFn_compMeasurePreserving (A L) (hp.iterate _)).trans ((hp.iterate _).quasiMeasurePreserving.ae_eq_comp ha)
  have eq : ∫ x, |birkhoffAverage ℝ T f L x - birkhoffAverage ℝ T f L (T^[k L] x)| ∂μ = ∫ x, ‖Y x‖ ∂μ := by
    apply integral_congr_ae
    filter_upwards [ha,shift,Lp.coeFn_sub (A L) (U^[k L] (A L))] with x a b s
    simp only [Y,s,Pi.sub_apply,a,b,Real.norm_eq_abs]
  rw [eq,integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable Y), ← eLpNorm_one_eq_lintegral_enorm]
  calc
    _ ≤ ‖Y‖ := ENNReal.toReal_mono (Lp.memLp Y).2.ne (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞)≤2) (Lp.aestronglyMeasurable Y))
    _ = dist (A L) (U^[k L] (A L)) := (dist_eq_norm ..).symm
    _ ≤ dist (A L) (V:Lp ℝ 2 μ) + dist (V:Lp ℝ 2 μ) (U^[k L] (A L)) := dist_triangle ..
    _ = _ := by
      have ip (n : ℕ) : Isometry (U^[n]) := by
        induction n with
        | zero => exact fun _ _ => rfl
        | succ n ih => exact ih.comp iso
      have e := (ip (k L)).dist_eq (V:Lp ℝ 2 μ) (A L)
      rw [(fixed.iterate (k L)).eq] at e
      rw [e, dist_comm (V:Lp ℝ 2 μ)]
      ring

private abbrev PairPath := Path × Path
private abbrev PairWord (n : ℕ) := Raw n × Raw n
private def obs (n : ℕ) : PairPath → PairWord n := Prod.map (initial n) (initial n)
private def T : PairPath → PairPath := Prod.map shift shift
private def weight (P : Family) (n : ℕ) (a : PairWord n) := marginal P n a.1 * marginal P n a.2

private theorem weight_nn (P : Family) (n : ℕ) (a : PairWord n) : 0 ≤ weight P n a :=
  mul_nonneg (marginal_nonneg P n _) (marginal_nonneg P n _)

private theorem weight_sum (P : Family) (hP : Stationary P) (n : ℕ) : ∑ a, weight P n a = 1 := by
  simp [weight,Fintype.sum_prod_type, ← Finset.mul_sum,marginal_total P hP]

private theorem iterate_T (k : ℕ) : T^[k] = Prod.map shift^[k] shift^[k] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ,ih,Function.iterate_succ];rfl

private theorem obs_meas (n : ℕ) : Measurable (obs n) := (measurable_initial n).prodMap (measurable_initial n)

private theorem finite_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype β] [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    (H : α → β) (mh : Measurable H) (f : β → ℝ) :
    ∫ x, f (H x) ∂μ = ∑ b, μ.real (H ⁻¹' {b}) * f b := by
  have mf : Measurable f := measurable_of_countable f
  rw [← integral_map mh.aemeasurable mf.aestronglyMeasurable,integral_fintype (Integrable.of_finite)]
  simp only [map_measureReal_apply mh (measurableSet_singleton _),smul_eq_mul]

private theorem finite_memLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Fintype β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ] (H : α → β) (mh : Measurable H)
    (f : β → ℝ) : MemLp (fun x => f (H x)) 2 μ := by
  apply MemLp.of_bound (((measurable_of_countable f).comp mh).aestronglyMeasurable) (∑ b, ‖f b‖)
  exact Eventually.of_forall fun x => Finset.single_le_sum (fun b _ => norm_nonneg (f b)) (Finset.mem_univ (H x))

private theorem atom_prob {P : Family} (μ : Measure Path) [IsProbabilityMeasure μ]
    (hm : ∀ n, Matches P n μ) (n : ℕ) (a : PairWord n) :
    (μ.prod μ).real (obs n ⁻¹' {a}) = weight P n a := by
  have ev : obs n ⁻¹' {a} = atom a.1 ×ˢ atom a.2 := by ext x; exact Prod.ext_iff
  rw [ev,measureReal_prod_prod,hm,hm,weight]

private theorem separated_lower {P : Family} (μ : Measure Path) [IsProbabilityMeasure μ]
    (hm : ∀ n, Matches P n μ) (g : ℕ) {c C : ℝ} (hc : 0<c) (bounds : ProductBounds P g c C)
    (n : ℕ) (a b : PairWord n) :
    c^2 * weight P n a * weight P n b ≤
      (μ.prod μ).real ((fun x => (obs n x,obs n (T^[n+g] x))) ⁻¹' {(a,b)}) := by
  have hμ : law μ = P := by
    funext w
    apply Subtype.ext
    simpa only [← wordAtom_ofFn,List.ofFn_get,marginal,law,mass] using hm w.length w.get
  let E (u v : Raw n) := atom u ∩ shift^[n+g] ⁻¹' atom v
  have ev : (fun x => (obs n x,obs n (T^[n+g] x))) ⁻¹' {(a,b)} = E a.1 b.1 ×ˢ E a.2 b.2 := by
    rw [iterate_T]
    ext x
    change ((initial n x.1,initial n x.2),(initial n (shift^[n+g] x.1),initial n (shift^[n+g] x.2)))=(a,b) ↔ _
    simp only [Prod.ext_iff,E,atom,Set.mem_prod,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff]
    tauto
  have lo (u v : Raw n) : c*marginal P n u*marginal P n v ≤ μ.real (E u v) := by
    have H := (bounds g le_rfl (List.ofFn u) (List.ofFn v)).1
    rw [←hμ,BDC.PathJoint.joint_eq_event,List.length_ofFn,wordAtom_ofFn,wordAtom_ofFn,hμ] at H
    exact H
  rw [ev,measureReal_prod_prod]
  calc
    _ = (c*marginal P n a.1*marginal P n b.1)*(c*marginal P n a.2*marginal P n b.2) := by unfold weight;ring
    _ ≤ _ := mul_le_mul (lo _ _) (lo _ _) (mul_nonneg (mul_nonneg hc.le (marginal_nonneg ..)) (marginal_nonneg ..)) measureReal_nonneg

private theorem weighted_deviation {β : Type*} [Fintype β] (p : β → ℝ) (nn : ∀ a,0≤p a)
    (total : ∑ a, p a=1) (A : β → ℝ) {k : ℝ} (hk : 0≤k) (q : β → β → ℝ)
    (lower : ∀ a b, k*p a*p b ≤ q a b) :
    k*(∑ a, p a * |A a - ∑ b, p b*A b|) ≤ ∑ a, ∑ b, q a b*|A a-A b| := by
  have jensen (a : β) : |A a - ∑ b, p b*A b| ≤ ∑ b, p b*|A a-A b| := by
    have e : A a - ∑ b, p b*A b = ∑ b, p b*(A a-A b) := by simp [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,total]
    rw [e]
    simpa [abs_mul,abs_of_nonneg (nn _)] using Finset.abs_sum_le_sum_abs (fun b => p b*(A a-A b)) Finset.univ
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  calc
    _ ≤ k *(p a * ∑ b, p b*|A a-A b|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (jensen a) (nn a)) hk
    _ = ∑ b, (k*p a*p b)*|A a-A b| := by simp only [Finset.mul_sum,mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (lower a b) (abs_nonneg _)

private theorem mean_birkhoff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α → α} (hp : MeasurePreserving T μ μ) {F : α → ℝ} (hi : Integrable F μ) {L : ℕ} (hL : 0<L) :
    ∫ x, birkhoffAverage ℝ T F L x ∂μ = ∫ x, F x ∂μ := by
  have e (k : ℕ) : (∫ x, F (T^[k] x) ∂μ) = ∫ x, F x ∂μ := by
    rw [←integral_map (hp.iterate k).measurable.aemeasurable (show AEStronglyMeasurable F (μ.map (T^[k])) by
      rw [(hp.iterate k).map_eq];exact hi.aestronglyMeasurable),(hp.iterate k).map_eq]
  simp only [birkhoffAverage,birkhoffSum,smul_eq_mul,integral_const_mul]
  rw [integral_finsetSum (Finset.range L) (f := fun k x => F (T^[k] x)) (fun k _ => (show Integrable F (μ.map (T^[k])) by rw [(hp.iterate k).map_eq];exact hi).comp_measurable (hp.iterate k).measurable)]
  simp only [e,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ (show (L:ℝ)≠0 by exact_mod_cast hL.ne'),one_mul]

private theorem lift_average {w : ℕ} (f : Raw w → Raw w → ℝ) (L : ℕ) (x : PairPath) :
    pairAverage f L (obs (L+w) x).1 (obs (L+w) x).2 = birkhoffAverage ℝ T (fun z => f (obs w z).1 (obs w z).2) L x := by
  simp only [pairAverage,birkhoffAverage,birkhoffSum,smul_eq_mul,div_eq_inv_mul,←Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [iterate_T]
  congr 1 <;> funext j <;> exact (shift_iterate_apply _ _ _).symm

/-- The synchronized central empirical mean converges in L¹ under two
independent copies of the given stationary raw law. The block statistic may
be any real function of both words, including rectangular event indicators. -/
theorem pair_L1 {P : Family} (hP : Stationary P) (g : ℕ) {c C : ℝ} (hc : 0<c)
    (bounds : ProductBounds P g c C) {w : ℕ} (f : Raw w → Raw w → ℝ) :
    Tendsto (fun L : ℕ => ∑ x, ∑ y, marginal P (L+w) x * marginal P (L+w) y *
      |pairAverage f L x y - ∑ a, ∑ b, marginal P w a * marginal P w b * f a b|) atTop (𝓝 0) := by
  obtain ⟨μ,hm⟩ := exists_path_law P hP
  let ν : Measure PairPath := (μ:Measure Path).prod (μ:Measure Path)
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure ((μ:Measure Path).prod (μ:Measure Path)))
  have pres := measurePreserving_shift P hP μ hm
  have hp : MeasurePreserving T ν ν := pres.prod pres
  let F (z : PairPath) := f (obs w z).1 (obs w z).2
  let m := ∑ a : PairWord w, weight P w a*f a.1 a.2
  have fm : MemLp F 2 ν := finite_memLp ν (obs w) (obs_meas w) (fun a => f a.1 a.2)
  have ef : (∫ z, F z ∂ν) = m := by
    have e := finite_integral ν (obs w) (obs_meas w) (fun a => f a.1 a.2)
    exact e.trans (Finset.sum_congr rfl fun a _ => congrArg (· * f a.1 a.2) (atom_prob μ hm w a))
  let H (L : ℕ) := ∫ z, |birkhoffAverage ℝ T F L z - birkhoffAverage ℝ T F L (T^[L+w+g] z)| ∂ν
  have small : Tendsto H atTop (𝓝 0) := moving_L1 hp fm (fun L => L+w+g)
  have tiny : Tendsto (fun L => H L / c^2) atTop (𝓝 0) := by simpa using small.div_const (c^2)
  apply squeeze_zero' (Eventually.of_forall fun L => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (marginal_nonneg P _ _) (marginal_nonneg P _ _)) (abs_nonneg _)) _ tiny
  filter_upwards [eventually_gt_atTop 0] with L hL
  let n := L+w
  let A (a : PairWord n) := pairAverage f L a.1 a.2
  have lift (z : PairPath) : A (obs n z) = birkhoffAverage ℝ T F L z := lift_average f L z
  have em : ∑ a, weight P n a * A a = m := by
    have e := finite_integral ν (obs n) (obs_meas n) A
    have e' (a) : ν.real (obs n ⁻¹' {a}) = weight P n a := atom_prob μ hm n a
    simp only [e',lift] at e
    exact e.symm.trans ((mean_birkhoff hp (fm.integrable (by norm_num)) hL).trans ef)
  let obs2 (z : PairPath) := (obs n z,obs n (T^[n+g] z))
  have m2 : Measurable obs2 := (obs_meas n).prodMk ((obs_meas n).comp (hp.measurable.iterate _))
  let q (a b : PairWord n) := ν.real (obs2 ⁻¹' {(a,b)})
  have eh : H L = ∑ a, ∑ b, q a b*|A a-A b| := by
    have e := finite_integral ν obs2 m2 (fun ab => |A ab.1-A ab.2|)
    simpa only [Fintype.sum_prod_type,obs2,lift,q,H,n] using e
  have b := weighted_deviation (weight P n) (weight_nn P n) (weight_sum P hP n) A (sq_nonneg c) q (separated_lower μ hm g hc bounds n)
  rw [em,←eh] at b
  apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
  simpa only [mul_comm _ (c^2),Fintype.sum_prod_type,weight,A,n,m] using b

/-- One-source finite word averages. -/
theorem single_L1 {P : Family} (hP : Stationary P) (g : ℕ) {c C : ℝ} (hc : 0<c)
    (bounds : ProductBounds P g c C) {w : ℕ} (f : Raw w → ℝ) :
    Tendsto (fun L : ℕ => ∑ x, marginal P (L+w) x *
      |singleAverage f L x - ∑ a, marginal P w a * f a|) atTop (𝓝 0) := by
  have p := pair_L1 hP g hc bounds (fun a (_ : Raw w) => f a)
  simpa only [singleAverage,pairAverage,mul_right_comm _ _ (f _),←Finset.sum_mul,←Finset.mul_sum,
    marginal_total P hP,mul_one,one_mul,mul_right_comm] using p

/-- Products at the same time along the two paths average to the product
of the single-path means. No independence across times within a path is used. -/
theorem product_L1 {P : Family} (hP : Stationary P) (g : ℕ) {c C : ℝ} (hc : 0<c)
    (bounds : ProductBounds P g c C) {w : ℕ} (f h : Raw w → ℝ) :
    Tendsto (fun L : ℕ => ∑ x, ∑ y, marginal P (L+w) x * marginal P (L+w) y *
      |pairAverage (fun a b => f a*h b) L x y - (∑ a, marginal P w a*f a)*(∑ b, marginal P w b*h b)|) atTop (𝓝 0) := by
  have e : (∑ a, ∑ b, marginal P w a*marginal P w b*(f a*h b)) =
      (∑ a, marginal P w a*f a)*(∑ b, marginal P w b*h b) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simpa only [e] using pair_L1 hP g hc bounds (fun a b => f a*h b)

end
end BDC.EmpiricalWindows
