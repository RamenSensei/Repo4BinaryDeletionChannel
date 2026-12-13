import BDC.SupportEdit
import BDC.Claims

namespace BDC.Variational
open BDC.Channel BDC.Information BDC.Source BDC.Rate BDC.EditCost BDC.Thinning BDC.SupportEdit
open BDC.Cylinders (Stationary Family mass)
open scoped BigOperators Topology
open Filter
noncomputable section

/-- A fixed positive gain per raw grid cell survives the unrestricted block
capacity limit, including a bounded start/end charge. -/
theorem grid_limit {d R gain B : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) {w : ℕ} (hw : 0 < w)
    (h : ∀ k : ℕ, (k*w:ℕ)*R+k*gain-B ≤ blockCapacity d (k*w)) :
    R + gain / w ≤ capacity d := by
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have t : Tendsto (fun k : ℕ => k*w) atTop atTop := by
    apply tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hw) tendsto_id
  have a := (optimum_rate_tends_capacity hd hd1).comp t
  have b := (tendsto_const_div_atTop_nhds_zero_nat B).comp t
  have lhs : Tendsto (fun k : ℕ => R + gain / w - B / (k*w:ℕ)) atTop (𝓝 (R + gain / w)) := by
    simpa only [sub_zero,Function.comp_apply] using (tendsto_const_nhds (x := R+gain/w)).sub b
  apply le_of_tendsto_of_tendsto lhs a
  filter_upwards [eventually_gt_atTop 0] with k hk
  change _ ≤ blockCapacity d (k*w) / (k*w:ℕ)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkw : (0:ℝ) < (k*w:ℕ) := by exact_mod_cast Nat.mul_pos hk hw
  apply (le_div_iff₀ hkw).mpr
  calc
    _ = (k*w:ℕ)*R+k*gain-B := by push_cast; field_simp
    _ ≤ _ := h k

private theorem budget {X E : Type*} (q : X → ℝ) (θ U l ε pJ : ℝ) (cs : List (Cell X E))
    (h : ∀ c ∈ cs, ∑ x ∈ c.source, q x = pJ) :
    editBudget q θ U l ε cs = cs.length * ((U/l)*(1+ε)*θ*pJ) := by
  induction cs with
  | nil => simp [editBudget]
  | cons c cs ih =>
    rw [show editBudget q θ U l ε (c::cs) = ((U/l)*(1+ε)*θ*∑ x ∈ c.source, q x) +
      editBudget q θ U l ε cs by rfl, h c (by simp),ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

/-- Finite data needed for an edited grid. The last inequality concerns
expected row scores for the specified sweep, before the KL and rate bounds. -/
structure Grid (d : ℝ) (P : Family) (w k : ℕ) (J : Word) (θ U l ε gain : ℝ) where
  cells : List (Cell (Atom P (k*w)) (Word × Word))
  count : cells.length = k
  separate : cells.Pairwise BDC.EditCost.separate
  compared : ∀ a ∈ cells, Compared (ref P (k*w)) θ U l ε a
  source_mass : ∀ a ∈ cells, ∑ x ∈ a.source, ref P (k*w) x = mass P J
  score_gain :
    let q := ref P (k*w)
    let s (x : Atom P (k*w)) := rowScore d (1-d) (retained d P) (List.ofFn x.val)
    (∑ x, q x * s x) + k*(θ*mass P J)*gain ≤ ∑ x, sweep q θ cells q x * s x

/-- The expected local-score gain and the finite support comparison imply
strict improvement in the unrestricted capacity, with an explicit gap. -/
theorem grid_rate {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (P : Family) (hP : Stationary P)
    (g : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (bounds : ProductBounds P g c C)
    (letters : ∀ b : Bool, 0 < mass P [b])
    {D : ℝ} (hD : 0 ≤ D) (seam : ∀ n m, BDC.MeanScore.seam d P n m ≤ D)
    {w : ℕ} (hw : 0 < w) (J : Word) {θ U l ε gain : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hU : 0 ≤ U) (hl : 0 < l)
    (grid : ∀ k, Nonempty (Grid d P w k J θ U l ε gain)) :
    rate d P + (θ*mass P J)*(gain - (U/l)*(1+ε)/Real.log 2)/w ≤ capacity d := by
  obtain ⟨B,_,hm⟩ := BDC.MeanScore.mean_within_constant hd hd1 P hP g hc hC bounds letters hD seam
  apply grid_limit hd.le hd1.le hw (B := B)
  intro k
  obtain ⟨G⟩ := grid k
  have h := swept_information hd hd1 P hP g hc hC bounds letters (k*w) G.cells hθ hθ1 hU hl G.separate G.compared
  dsimp only at h
  have hz := G.score_gain
  dsimp only at hz
  rw [sum_ref_stat P (k*w) (fun x => rowScore d (1-d) (retained d P) (List.ofFn x))] at hz
  rw [budget _ _ _ _ _ _ _ G.source_mass,G.count] at h
  have low := (abs_le.mp (hm (k*w))).1
  unfold BDC.MeanScore.mean at low
  simp only [div_eq_mul_inv] at h ⊢
  linear_combination (norm := (ring_nf; rfl)) h + hz + low

/-- The exact choice from VI.B. It is positive even for a very rare target
core and costs at most ε times the target mass. -/
theorem propensity {pJ pK ε : ℝ} (hj : 0 < pJ) (hk : 0 < pK) (he : 0 < ε) (he1 : ε < 1) :
    let θ := ε * min 1 (pK/pJ)
    0 < θ ∧ θ < 1 ∧ θ*pJ ≤ ε*pK := by
  dsimp only
  refine ⟨mul_pos he (lt_min zero_lt_one (div_pos hk hj)), ?_, ?_⟩
  · exact (mul_le_of_le_one_right he.le (min_le_left ..)).trans_lt he1
  · rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ he.le
    exact (le_div_iff₀ hj).mp (min_le_right ..)

/-- A stationary source missing one letter has a deterministic one-symbol
marginal, hence zero information rate under the unmarked deletion channel. -/
theorem unary_rate {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (P : Family) (hP : Stationary P)
    (b : Bool) (hb : mass P [b] = 0) : rate d P = 0 := by
  let z : Raw 1 := fun _ => !b
  have off (x : Raw 1) (hx : x ≠ z) : marginal P 1 x = 0 := by
    have single : x 0 = b := by
      by_contra hn
      apply hx
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      cases b <;> cases he : x 0 <;> simp_all [z]
    simpa [marginal,List.ofFn_succ,single] using hb
  have dz : marginal P 1 z = 1 := by
    rw [←marginal_total P hP 1]
    exact (Finset.sum_eq_single z (fun x _ hx => off x hx) (by simp)).symm
  have dirac (x : Raw 1) : marginal P 1 x = if x=z then 1 else 0 := by
    by_cases h : x=z <;> simp [h,dz,off]
  have mu (y : Word) : outputMass d (1-d) (marginal P 1) y = row d (1-d) (List.ofFn z) y := by
    simp [outputMass,dirac,ite_mul]
  have unit : blockInfo d P 1 = 0 := by
    simp [blockInfo,mutualInfoBits,mu,dirac,ite_mul,sumWords]
  have nneg (n : ℕ) : 0 ≤ blockInfo d P (n+1)/(n+1:ℝ) :=
    div_nonneg (mutualInfo_nonneg hd (sub_nonneg.mpr hd1) _ (marginal_nonneg P _) (marginal_total P hP _)) (by positivity)
  have bd : BddBelow (Set.range (fun n : ℕ => blockInfo d P (n+1)/(n+1:ℝ))) :=
    ⟨0,fun _ ⟨n,h⟩ => h ▸ nneg n⟩
  apply le_antisymm _ (le_ciInf nneg)
  simpa only [Nat.zero_add,Nat.cast_zero,zero_add,div_one,unit] using ciInf_le bd 0

/-- Two remaining geometric statements before choosing a supported core
pair. The constants for the seam and the edit loss must work for all pairs
and all grid sizes. This form prevents a core-dependent charge from being
used as if it were bounded in the contrast argument. -/
def FiniteEditGeometry (d : ℝ) (P : Family) (g : ℕ) (c C : ℝ) : Prop :=
  ∃ D S : ℝ, 0 ≤ D ∧ (∀ n m, BDC.MeanScore.seam d P n m ≤ D) ∧
  ∀ J K : Word, J.length = K.length → J ≠ K → 0 < mass P J → 0 < mass P K →
  let θ := (1/20:ℝ)*min 1 (mass P K / mass P J)
  let gain := rowScore d (1-d) (retained d P) K - rowScore d (1-d) (retained d P) J - S
  ∀ k, Nonempty (Grid d P (J.length+2*g) k J θ (C^2/c) (c^2/C) (1/20) gain)

/-- Reduction of ordinary TIT Theorem 1 to positive capacity and the
explicit finite geometric estimates above. This is a conditional theorem. -/
theorem product_of_geometry
    (positive : ∀ d : ℝ, 0 < d → d < 1 → 0 < capacity d)
    (geometry : ∀ d : ℝ, 0 < d → d < 1 → ∀ P : Family, Stationary P → 0 < rate d P →
      ∀ g c C, 0 < c → c ≤ C → ProductBounds P g c C → FiniteEditGeometry d P g c C) :
    BDC.Claims.ProductNonattainment := by
  intro d hd hd1 P hP ex
  by_cases hr : 0 < rate d P
  · obtain ⟨g,c,C,hc,hcC,hb⟩ := ex
    have hC := hc.trans_le hcC
    have letters (b : Bool) : 0 < mass P [b] := by
      by_contra! h
      have u := unary_rate hd.le hd1.le P hP b (le_antisymm h (P _).property.1)
      linarith
    obtain ⟨D,S,hD,hs,gr⟩ := geometry d hd hd1 P hP hr g c C hc hcC hb
    let l := c^2/C
    let U := C^2/c
    let cost := (U/l)*(1+(1/20:ℝ))/Real.log 2
    have hl : 0 < l := div_pos (sq_pos_of_pos hc) hC
    have hU : 0 < U := div_pos (sq_pos_of_pos hC) hc
    obtain ⟨J,K,hlen,hJ,hK,gap⟩ :=
      BDC.Contrast.unbounded_supported_contrast hd hd1 P hP g hc hC hb letters hD hs (max 0 (S+cost))
    have scorepos := (le_max_left 0 (S+cost)).trans_lt gap
    have ne : J ≠ K := by rintro rfl; simpa using scorepos
    have hw : 0 < J.length+2*g := by
      have leng : 0 < J.length := by
        by_contra! nh
        have j0 := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero nh)
        have k0 := List.length_eq_zero_iff.mp (by omega : K.length=0)
        exact ne (j0.trans k0.symm)
      omega
    let θ := (1/20:ℝ)*min 1 (mass P K / mass P J)
    obtain ⟨hθ,hθ',_⟩ := propensity hJ hK (by norm_num : 0<(1/20:ℝ)) (by norm_num : (1/20:ℝ)<1)
    have h := grid_rate hd hd1 P hP g hc hC hb letters hD hs hw J hθ.le hθ' hU.le hl (gr J K hlen ne hJ hK)
    have hgain := (le_max_right 0 (S+cost)).trans_lt gap
    have net : 0 < rowScore d (1-d) (retained d P) K-rowScore d (1-d) (retained d P) J-S-cost := by linarith
    have hp := div_pos (mul_pos (mul_pos hθ hJ) net) (Nat.cast_pos.mpr hw)
    change rate d P+_ ≤ capacity d at h
    exact (lt_add_of_pos_right (rate d P) hp).trans_le h
  · exact (le_of_not_gt hr).trans_lt (positive d hd hd1)

end
end BDC.Variational
