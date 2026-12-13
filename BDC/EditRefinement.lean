import BDC.CyclicRawEdit

/-! TIT VI.B, p.14. Quantitative small divergence for the genuine raw grid
with reference-supported buffered resampling. All reported costs are in bits. -/
namespace BDC.EditRefinement
open BDC.Cylinders BDC.Source BDC.SupportEdit BDC.EditCost BDC.RawGrid BDC.CyclicGeometry
open scoped BigOperators
noncomputable section

/-- This is the ordinary raw-word law after the sweep, extended by zero on
the forbidden cylinders of its own reference. -/
def gridCost (P : Family) (k L : ℕ) (J K : Word) (θ : ℝ) :=
  let n := k*(J.length+2*L)
  let q := ref P n
  kl (extend (sweep q θ (cells P k L J K) q)) (marginal P n)/Real.log 2

private theorem grid_bound (P : Family) (k L : ℕ) (J K : Word) {θ ε U l A : ℝ}
    (ht : 0≤θ) (ht1 : θ<1) (he : θ≤ε) (he1 : ε≤1)
    (hu : 0≤U) (hl : 0<l) (hA : 0≤A) (close : U/l≤1+A*ε)
    (comp : ∀ c∈cells P k L J K, Compared (ref P _) θ U l ε c)
    (common : ∀ c∈cells P k L J K, ∑ x∈c.source,ref P _ x=mass P J) :
    gridCost P k L J K θ ≤ (2+2*A)*ε*k*θ*mass P J/Real.log 2 := by
  dsimp only [gridCost]
  rw [kl_extend]
  have h := sequential_edit_small _ (fun x=>ref_pos x) ht ht1 he he1 hu hl hA close
    _ (cells_separate ..) comp common
  exact div_le_div_of_nonneg_right (by simpa only [cells_length] using h) (Real.log_nonneg (by norm_num))

/-- The comparison ratio is the ratio of the two buffered cylinder bounds.
Only source and target words of positive reference probability are used.
The edit propensity is precisely the one in TIT VI.B. -/
theorem stationary_grid {P : Family} (st : Stationary P) {g L : ℕ} {c C ε A : ℝ}
    (hc : 0<c) (hC : 0<C) (bounds : ProductBounds P g c C) (hL : g≤L)
    (ep : 0<ε) (et : ε<1) (hA : 0≤A) (close : (C^2/c)/(c^2/C)≤1+A*ε)
    (k : ℕ) (J K : Word) (len : J.length=K.length) (ne : J≠K)
    (jpos : 0<mass P J) (kpos : 0<mass P K) :
    let θ := ε*min 1 (mass P K / mass P J)
    gridCost P k L J K θ ≤ (2+2*A)*ε*k*θ*mass P J/Real.log 2 := by
  let θ := ε*min 1 (mass P K / mass P J)
  obtain ⟨ht,ht1,cap⟩ := BDC.Variational.propensity jpos kpos ep et
  apply grid_bound P k L J K ht.le ht1 (mul_le_of_le_one_right ep.le (min_le_left ..)) et.le
    (div_nonneg (sq_nonneg _) hc.le) (div_pos (sq_pos_of_pos hc) hC) hA close
  · intro z hz
    obtain ⟨a,b,rfl,hn⟩ := in_grid hz
    exact RawGrid.compared st hc hC bounds hL _ a b J K len ne hn kpos cap
  · intro z hz
    obtain ⟨a,b,rfl,hn⟩ := in_grid hz
    exact event_mass P st _ a L b J hn

private theorem comparison_near_one {ε : ℝ} (he : 0<ε) (small : ε≤1/10) :
    ((1+ε)^2/(1-ε))/((1-ε)^2/(1+ε)) ≤ 1+12*ε := by
  have low : 0<1-ε := by linarith
  have high : 0<1+ε := by linarith
  have q : (1+ε)/(1-ε)≤1+3*ε := by
    apply (div_le_iff₀ low).mpr
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr small)]
  have q3 := pow_le_pow_left₀ (div_pos high low).le q 3
  have s2 := mul_le_mul_of_nonneg_left small he.le
  have s3 := mul_le_mul_of_nonneg_left s2 he.le
  calc
    _ = ((1+ε)/(1-ε))^3 := by field_simp
    _ ≤ (1+3*ε)^3 := q3
    _ ≤ _ := by nlinarith

/-- For a ψ-mixing reference the buffer width is chosen uniformly before
choosing the words or grid size. Its KL cost per cell is bounded by the
explicit constant `26 / log 2` times `ε * θ * P(J)` in bits. -/
theorem psi_grid {P : Family} (st : Stationary P) (mix : PsiMixing P)
    {ε : ℝ} (ep : 0<ε) (small : ε≤1/10) :
    ∃ g : ℕ, ∀ L≥g, ∀ (k : ℕ) (J K : Word), J.length=K.length → J≠K →
      0<mass P J → 0<mass P K →
      let θ := ε*min 1 (mass P K / mass P J)
      gridCost P k L J K θ ≤ 26*ε*k*θ*mass P J/Real.log 2 := by
  obtain ⟨g,bounds⟩ := mix ε ep
  refine ⟨g,fun L hL k J K len ne jp kp => ?_⟩
  have t := stationary_grid st (by linarith : 0<1-ε) (by linarith : 0<1+ε)
    bounds hL ep (by linarith) (by norm_num : (0:ℝ)≤12)
    (comparison_near_one ep small) k J K len ne jp kp
  norm_num only [show (2+2*(12:ℝ))=26 by norm_num] at t
  exact t

/-- The same bit-cost estimate for the actual reference phase, without
requiring that individual phases be invariant under a one-symbol shift. -/
theorem phase_grid {P : Family} (S : System P) (i : Fin S.h) {L : ℕ}
    (divL : S.h∣L) (hL : S.G≤L) {ε A : ℝ} (ep : 0<ε) (et : ε<1) (hA : 0≤A)
    (close : (S.C^2/S.c)/(S.c^2/S.C)≤1+A*ε)
    (k : ℕ) (J K : Word) (len : J.length=K.length) (ne : J≠K)
    (dj : S.h∣J.length) (jpos : 0<mass (S.phases i) J) (kpos : 0<mass (S.phases i) K) :
    let T := S.phases i
    let θ := ε*min 1 (mass T K / mass T J)
    gridCost T k L J K θ ≤ (2+2*A)*ε*k*θ*mass T J/Real.log 2 := by
  let T := S.phases i
  obtain ⟨ht,ht1,cap⟩ := BDC.Variational.propensity jpos kpos ep et
  apply grid_bound T k L J K ht.le ht1 (mul_le_of_le_one_right ep.le (min_le_left ..)) et.le
    (div_nonneg (sq_nonneg _) S.lower_pos.le) (div_pos (sq_pos_of_pos S.lower_pos) S.upper_pos) hA close
  · intro z hz
    obtain ⟨a,b,rfl,hn,ha,hb⟩ := CyclicRawEdit.aligned_grid divL dj hz
    exact CyclicRawEdit.compared S i _ a L b J K hn ha hb divL dj hL len ne kpos cap
  · intro z hz
    obtain ⟨a,b,rfl,hn,ha,_⟩ := CyclicRawEdit.aligned_grid divL dj hz
    exact CyclicRawEdit.aligned_mass S i _ a L b J hn ha divL

end
end BDC.EditRefinement
