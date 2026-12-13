import BDC.SharpGrid
import BDC.ManuscriptScores
import BDC.PhaseGridCharge

/- TIT VI.B–C and Chinese equations (14)–(16) on complete aligned grids.
   The same B₆ and remainder work for every admissible pair and every k.
   No assumption about the score gain or the costs of old cuts is supplied. -/
namespace BDC.SharpGain
open BDC.Channel BDC.Information BDC.Source BDC.Rate BDC.Thinning
open BDC.Cylinders (Stationary Family mass)
open BDC.CyclicGeometry BDC.CyclicMean BDC.MeanScore BDC.CyclicVariation
open BDC.SupportEdit BDC.RawGrid BDC.CoupledEdit
noncomputable section

set_option maxHeartbeats 1800000 in
theorem sharp_grid_gain {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    {P : Family} (S : System P) (st : Stationary P) (hr : 0 < rate d P)
    (L : ℕ) (aligned : S.h ∣ L) (large : S.G ≤ L)
    {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    ∃ B₆ remainder : ℝ, ∀ (i : Fin S.h) (J V : Word), J.length = V.length →
      S.h ∣ J.length → J ≠ V → 0 < mass (S.phases i) J → 0 < mass (S.phases i) V →
      ∀ k : ℕ,
        let n := k * (J.length + 2 * L)
        let T := S.phases i
        let θ := ε * min 1 (mass T V / mass T J)
        let Q := retained d P
        let score := rowScore d (1-d) Q
        let δ := score V - score J
        let p := editedWeights T k L J V θ
        let B₃ := Real.log ((S.C^2/S.c)/(S.c^2/S.C))/Real.log 2 +
          Real.log ((1+ε)/(1-ε))/Real.log 2
        (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧
        EditRefinement.gridCost T k L J V θ ≤ k * B₃ * θ * mass T J ∧
        mean d T Q n + k * (θ * mass T J) * (δ - B₆) ≤
          ∑ x, p x * score (List.ofFn x) ∧
        n * rate d P - remainder + k * (θ * mass T J) * (δ - B₆ - B₃) ≤
          mutualInfoBits d (1-d) p := by
  have letters (b : Bool) : 0 < mass P [b] := by
    by_contra! h
    have zero := Variational.unary_rate hd.le hd1.le P st b (le_antisymm h (P _).property.1)
    linarith
  let Q := retained d P
  have hQ := S.retained_positive hd hd1 st letters
  obtain ⟨K,hK,prod⟩ := product_constant hd hd1 S st letters
  have hk := zero_lt_one.trans_le hK
  obtain ⟨B,hpad⟩ := PatchScore.padding hd.le hd1.le Q hQ K hk prod L
  let A := 4 * bits K + 2 * B
  obtain ⟨D,_,charge⟩ := PhaseCharge.grid_of_genuine hd hd1 S st letters
    (S.genuine hd hd1 st letters hr)
  obtain ⟨M,_,meanBound⟩ := ManuscriptScores.all_lengths hd hd1 S st hr
  refine ⟨A+D,M+bits S.h,?_⟩
  intro i J V len hj ne pJ pV k
  let T := S.phases i
  let n := k * (J.length + 2 * L)
  let θ := ε * min 1 (mass T V / mass T J)
  let p := editedWeights T k L J V θ
  have old : Old S d i L D := fun n a b W hn ha hb hw hp =>
    charge i L n a b W large aligned ha hb hw hn hp
  obtain ⟨ht,ht1,cap⟩ := Variational.propensity pJ pV he he1
  obtain ⟨nonneg,total,gain,_⟩ :=
    edited_block_gain hd hd1 S st i letters L aligned large J V len hj ne pJ pV k
      ht.le ht1 cap old (A:=A) (by
        dsimp only
        intro x z moved h
        have plan := Patches.realized (S.phases i) k L J V len h
        have cmp := PatchScore.compare hd.le hd1.le Q hQ K hk prod L hpad J V plan [] rfl
        simpa only [Q,A,List.nil_append,List.map_map,Function.comp_def,oldCost] using cmp)
  have sharp := SharpGrid.phase_grid S i aligned large he he1 k J V len ne hj pJ pV
  refine ⟨nonneg,total,sharp,?_,?_⟩
  · simpa only [sub_add_eq_sub_sub] using gain
  have support (x : Raw n) (hx : 0 < p x) : 0 < marginal T n x := by
    unfold p editedWeights extend at hx
    split at hx
    next h => exact (Finset.mem_filter.mp h).2
    next => exact False.elim (lt_irrefl _ hx)
  have info := ScoreGain.edited_info_lower hd.le (sub_nonneg.mpr hd1.le) (by ring)
    p (marginal T n) nonneg (marginal_nonneg _ n) support total Q hQ
    (Nat.cast_pos.mpr S.positive) (S.output_le hd.le hd1 st i n)
  have lo := (abs_le.mp ((meanBound n).2 i)).1
  dsimp only [EditRefinement.gridCost,editedWeights,θ,n,Q,T,p,bits,div_eq_mul_inv]
    at sharp info lo gain ⊢
  linear_combination (norm := (ring_nf; rfl)) gain + info + sharp + lo

/-- In the block input hypothesis, q counts whole blocks and the gap in
    joint counts unspecified raw sites. This conversion precedes padding. -/
theorem from_block_gaps {T : Family} {h q : ℕ} (period : 0 < h) {c C : ℝ}
    (comparison : ∀ j ≥ q, ∀ u v : Word, h ∣ u.length → h ∣ v.length →
      c * mass T u * mass T v ≤ joint T (h*j) u v ∧
      joint T (h*j) u v ≤ C * mass T u * mass T v) :
    Claims.AlignedBounds T h (h*q) c C := by
  intro raw enough aligned u v hu hv
  obtain ⟨j,rfl⟩ := aligned
  exact comparison j (Nat.le_of_mul_le_mul_left enough period) u v hu hv

set_option maxHeartbeats 950000 in
/-- The phase and buffer are fixed before the choice of rare cores. In
    particular the same strictly positive per-cell improvement works for
    every complete grid, with exactly k*(m+2*L) raw sites and no spacers. -/
theorem positive_grids {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    {P : Family} (S : System P) (st : Stationary P) (hr : 0 < rate d P)
    (i : Fin S.h) (L : ℕ) (aligned : S.h ∣ L) (large : S.G ≤ L)
    {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    ∃ (J V : Word) (θ inc M : ℝ), J.length = V.length ∧ S.h ∣ J.length ∧ J ≠ V ∧
      0 < mass (S.phases i) J ∧ 0 < mass (S.phases i) V ∧ 0 < θ ∧ θ < 1 ∧
      θ = ε * min 1 (mass (S.phases i) V / mass (S.phases i) J) ∧
      0 < J.length + 2*L ∧ 0 < inc ∧ ∀ k : ℕ,
        let w := J.length + 2*L
        let weights := editedWeights (S.phases i) k L J V θ
        (∀ x, 0 ≤ weights x) ∧ (∑ x, weights x) = 1 ∧
          (k*w:ℕ) * rate d P + (k:ℝ) * inc - M ≤ mutualInfoBits d (1-d) weights := by
  have letters (b : Bool) : 0 < mass P [b] := by
    by_contra! h
    have zero := Variational.unary_rate hd.le hd1.le P st b (le_antisymm h (P _).property.1)
    linarith
  have hQ := S.retained_positive hd hd1 st letters
  obtain ⟨H,hH,seams⟩ := S.uniform_phase_seam hd hd1 st letters (S.genuine hd hd1 st letters hr)
  obtain ⟨B₆,M,estimate⟩ := sharp_grid_gain hd hd1 S st hr L aligned large he he1
  let B₃ := Real.log ((S.C^2/S.c)/(S.c^2/S.C))/Real.log 2 +
    Real.log ((1+ε)/(1-ε))/Real.log 2
  obtain ⟨J,V,hj,len,pJ,pV,gap⟩ := CyclicContrast.contrast hd hd1 S st letters hQ hH
    (fun j n m _ _ => seams j n m) i (max 0 (B₆+B₃))
  have ne : J ≠ V := by
    rintro rfl
    have := (le_max_left 0 (B₆+B₃)).trans_lt gap
    simp at this
  have width : 0 < J.length + 2*L := by
    have pos : 0 < J.length := by
      by_contra! h
      exact ne ((List.length_eq_zero_iff.mp (by omega : J.length = 0)).trans
        (List.length_eq_zero_iff.mp (by omega : V.length = 0)).symm)
    omega
  let θ := ε * min 1 (mass (S.phases i) V / mass (S.phases i) J)
  obtain ⟨ht,ht1,_⟩ := Variational.propensity pJ pV he he1
  let score := rowScore d (1-d) (retained d P)
  have net : 0 < score V - score J - B₆ - B₃ := by
    have h : B₆+B₃ < score V - score J := (le_max_right 0 (B₆+B₃)).trans_lt gap
    linarith
  let inc := θ * mass (S.phases i) J * (score V - score J - B₆ - B₃)
  refine ⟨J,V,θ,inc,M,len,hj,ne,pJ,pV,ht,ht1,rfl,width,mul_pos (mul_pos ht pJ) net,?_⟩
  intro k
  obtain ⟨nonneg,total,_,_,gain⟩ := estimate i J V len hj ne pJ pV k
  refine ⟨nonneg,total,?_⟩
  dsimp only [inc,θ,score,B₃] at gain ⊢
  linear_combination (norm := (ring_nf; rfl)) gain

end
end BDC.SharpGain
