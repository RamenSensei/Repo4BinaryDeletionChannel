import BDC.Corrections
import BDC.SharpGain
import BDC.ResetRate

/-! Prefixes of genuine edited grids give strict stationary improvement at
all sufficiently large raw lengths, including lengths between grid endpoints. -/
namespace BDC.StationaryEditWindows
open BDC.Channel BDC.Information BDC.Rate BDC.CyclicGeometry BDC.CyclicVariation
open BDC.Cylinders (Stationary Family mass)
open BDC.IndependentBlocks BDC.Corrections Filter Finset
open scoped BigOperators
noncomputable section

/-- The first grid endpoint at or beyond a positive raw window length. -/
def coveringCells (n width : ℕ) : ℕ := (n-1)/width + 1

theorem covering {n width : ℕ} (hn : 0<n) (hw : 0<width) :
    n ≤ coveringCells n width * width ∧ coveringCells n width * width < n+width := by
  have divmod := Nat.mod_add_div (n-1) width
  have small := Nat.mod_lt (n-1) hw
  rw [Nat.mul_comm width] at divmod
  simp only [coveringCells,Nat.add_mul,one_mul]
  omega

/-- The actual raw prefix marginal of a longer input law. -/
def takePrefix {n r t : ℕ} (split : n+r=t) (p : InputLaw t) : InputLaw n := by
  subst t
  refine ⟨fun x => ∑ y : Raw r, p.val (Fin.append x y),
    fun _ => sum_nonneg (fun _ _ => p.property.1 _), ?_⟩
  exact (BDC.MaskWindow.sum_pair (n:=n) (m:=r) p.val).symm.trans p.property.2

theorem prefix_information {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {n r t : ℕ}
    (split : n+r=t) (p : InputLaw t) :
    mutualInfoBits d (1-d) p.val ≤ mutualInfoBits d (1-d) (takePrefix split p).val+r := by
  subst t
  simpa only [takePrefix] using (BDC.PhaseInformation.ends hd hd1 p).1.2

/-- A fixed linear information gain on full grids pays for a bounded raw
suffix and the hidden binomial length of the actual n-site prefix. -/
theorem of_linear_gain {d R inc B : ℝ} (hd : 0≤d) (hd1 : d≤1) {w : ℕ}
    (hw : 0<w) (hR : 0≤R) (hi : 0 < inc) (grid : (k : ℕ) → InputLaw (k*w))
    (gain : ∀ k : ℕ, (k*w:ℕ)*R+k*inc-B ≤ mutualInfoBits d (1-d) (grid k).val) :
    ∀ᶠ n : ℕ in atTop, let k := coveringCells n w
      ∃ (split : n+(k*w-n)=k*w), k*w-n < w ∧
        n*R + cost d (1-d) n < mutualInfoBits d (1-d) (takePrefix split (grid k)).val := by
  have wp : 0<(w:ℝ) := Nat.cast_pos.mpr hw
  obtain ⟨K,_,lengthBound⟩ := BDC.ResetRate.cost_linear hd hd1 (div_pos (half_pos hi) wp)
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt ((K+B+w)/(inc/2))
  filter_upwards [eventually_ge_atTop (k₀*w), eventually_gt_atTop (0:ℕ)] with n large hn
  let k := coveringCells n w
  have ⟨cover, last⟩ := covering hn hw
  change n ≤ k*w at cover
  change k*w < n+w at last
  have split : n+(k*w-n)=k*w := by omega
  have small : k*w-n < w := by omega
  have hk : k₀ ≤ k := Nat.le_of_mul_le_mul_right (large.trans cover) hw
  have cutoff : K+B+w < k*(inc/2) := (div_lt_iff₀ (half_pos hi)).mp
    (hk₀.trans_le (by exact_mod_cast hk))
  have realCover : (n:ℝ) ≤ k*w := by exact_mod_cast cover
  have lengthCost := (lengthBound n).trans (add_le_add
    (mul_le_mul_of_nonneg_left realCover (div_pos (half_pos hi) wp).le) (le_refl K))
  rw [show inc/2/w*((k:ℝ)*w)=(k:ℝ)*(inc/2) by field_simp] at lengthCost
  have rawRate := mul_le_mul_of_nonneg_right realCover hR
  have lost := prefix_information hd hd1 split (grid k)
  have rsmall : ((k*w-n:ℕ):ℝ) < w := by exact_mod_cast small
  have full := gain k
  rw [Nat.cast_mul] at full
  exact ⟨split,small,by linarith only [cutoff,lengthCost,rawRate,lost,rsmall,full]⟩

/-- Each n-site candidate is the prefix of the same specified sequential
edit rule on the covering grid; its independent-block uniform-phase source
strictly improves P at every sufficiently large n. -/
theorem aligned_windows {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family}
    (S : System P) (hP : Stationary P) (positive : 0<rate d P) (i : Fin S.h)
    (L : ℕ) (aligned : S.h ∣ L) (large : S.G ≤ L)
    {ε : ℝ} (he : 0<ε) (he1 : ε<1) :
    ∃ (J V : Word) (θ : ℝ), J.length=V.length ∧ S.h ∣ J.length ∧ J≠V ∧
      0<mass (S.phases i) J ∧ 0<mass (S.phases i) V ∧ 0<θ ∧ θ<1 ∧
      θ=ε*min 1 (mass (S.phases i) V/mass (S.phases i) J) ∧
      ∀ᶠ n : ℕ in atTop, let w := J.length+2*L; let k := coveringCells n w
        ∃ (grid : InputLaw (k*w)) (hn : 0<n) (split : n+(k*w-n)=k*w),
          grid.val=editedWeights (S.phases i) k L J V θ ∧ k*w-n<w ∧
          let p := takePrefix split grid
          n*rate d P+cost d (1-d) n < mutualInfoBits d (1-d) p.val ∧
          Stationary (blockStationary p hn) ∧ rate d P < rate d (blockStationary p hn) := by
  obtain ⟨J,V,θ,inc,B,len,divJ,ne,pJ,pV,hθ,hθ',theta,hw,hi,gain⟩ :=
    SharpGain.positive_grids hd hd1 S hP positive i L aligned large he he1
  let w := J.length+2*L
  let grid (k : ℕ) : InputLaw (k*w) :=
    ⟨editedWeights (S.phases i) k L J V θ,(gain k).1,(gain k).2.1⟩
  have all := of_linear_gain hd.le hd1.le hw positive.le hi grid (fun k => (gain k).2.2)
  refine ⟨J,V,θ,len,divJ,ne,pJ,pV,hθ,hθ',theta,?_⟩
  filter_upwards [all,eventually_gt_atTop (0:ℕ)] with n h hn
  obtain ⟨split,small,paid⟩ := h
  exact ⟨grid (coveringCells n w),hn,split,rfl,small,paid,
    strict_stationary_improvement hd.le hd1.le _ hn P paid⟩

/-- Specialization to the smallest buffer provided as part of this system. -/
theorem all_lengths {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family}
    (S : System P) (hP : Stationary P) (positive : 0<rate d P) (i : Fin S.h)
    {ε : ℝ} (he : 0<ε) (he1 : ε<1) :
    ∃ (J V : Word) (θ : ℝ), J.length=V.length ∧ J≠V ∧
      0<mass (S.phases i) J ∧ 0<mass (S.phases i) V ∧ 0<θ ∧ θ<1 ∧
      θ=ε*min 1 (mass (S.phases i) V/mass (S.phases i) J) ∧
      ∀ᶠ n : ℕ in atTop, let w := J.length+2*S.G; let k := coveringCells n w
        ∃ (grid : InputLaw (k*w)) (hn : 0<n) (split : n+(k*w-n)=k*w),
          grid.val=editedWeights (S.phases i) k S.G J V θ ∧ k*w-n<w ∧
          let p := takePrefix split grid
          n*rate d P+cost d (1-d) n < mutualInfoBits d (1-d) p.val ∧
          Stationary (blockStationary p hn) ∧ rate d P < rate d (blockStationary p hn) := by
  obtain ⟨J,V,θ,len,_,ne,pJ,pV,hθ,hθ',theta,windows⟩ :=
    aligned_windows hd hd1 S hP positive i S.G S.divisible le_rfl he he1
  exact ⟨J,V,θ,len,ne,pJ,pV,hθ,hθ',theta,windows⟩

end
end BDC.StationaryEditWindows
