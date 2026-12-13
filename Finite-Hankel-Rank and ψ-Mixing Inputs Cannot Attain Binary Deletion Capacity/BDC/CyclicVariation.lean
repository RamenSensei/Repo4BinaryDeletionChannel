import BDC.CyclicRawEdit
import BDC.CyclicContrast
import BDC.CyclicProbe

/-! Positive-density variation under a fixed true phase law. The comparator
is the *stationary* retained law. Its phase-domination factor pays log₂ h only
once per finite block, while eligible edits have positive grid density. -/
namespace BDC.CyclicVariation
open BDC.Channel BDC.Information BDC.Source BDC.Rate BDC.Thinning BDC.RawGrid BDC.CoupledEdit
open BDC.Cylinders (Stationary Family mass)
open BDC.CyclicGeometry BDC.CyclicMean BDC.SupportEdit BDC.EditCost BDC.MeanScore
open scoped BigOperators
noncomputable section

/-- Aligned two-cut estimate on an original phase law. The starting phase
of the core is exactly i since both the left outside and its buffer are aligned. -/
def Old {P : Family} (S : System P) (d : ℝ) (i : Fin S.h) (L : ℕ) (D : ℝ) : Prop :=
  ∀ n a b (J : Word), n=a+L+J.length+L+b → S.h∣a → S.h∣b → S.h∣J.length → 0<mass (S.phases i) J →
    ∑ x ∈ event (S.phases i) n a L J, ref (S.phases i) n x *
      (cutCost d (List.ofFn x.val) a + cutCost d (List.ofFn x.val) (a+(J.length+2*L))) ≤ D*mass (S.phases i) J

private theorem list_lower {α : Type*} (cs : List α) (v : ℝ) (f : α → ℝ)
    (h : ∀ a ∈ cs, v ≤ f a) : cs.length * v ≤ (cs.map f).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,List.map_cons,List.sum_cons]
    linarith [ih (fun c' h' => h c' (List.mem_cons_of_mem _ h')), h c (by simp)]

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

/-- Actual normalized weights are obtained by sequentially resampling the cells,
then extending the resulting law from its supported atoms to all binary words. -/
def editedWeights (T : Family) (k L : ℕ) (J V : Word) (θ : ℝ) :
    Raw (k*(J.length+2*L)) → ℝ :=
  let q := ref T (k*(J.length+2*L))
  extend (sweep q θ (cells T k L J V) q)

set_option maxHeartbeats 1500000 in
private theorem swept {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P) (hP : Stationary P)
    (i : Fin S.h) (letters : ∀ b : Bool, 0 < mass P [b])
    (n : ℕ) (cs : List (Cell (Atom (S.phases i) n) (Word × Word)))
    {θ U l ε : ℝ} (hθ : 0≤θ) (hθ1 : θ<1) (hU : 0≤U) (hl : 0<l)
    (sep : cs.Pairwise separate) (comp : ∀ z ∈ cs, Compared (ref (S.phases i) n) θ U l ε z) :
    let q := ref (S.phases i) n
    let p := sweep q θ cs q
    (∀ x, 0 ≤ extend p x) ∧ (∑ x, extend p x) = 1 ∧
    (∑ x, p x * rowScore d (1-d) (retained d P) (List.ofFn x.val)) -
      (editBudget q θ U l ε cs + Real.log S.h)/Real.log 2 ≤ mutualInfoBits d (1-d) (extend p) := by
  let T := S.phases i
  let q := ref T n
  let p := sweep q θ cs q
  have qt : ∑ x,q x=1 := by rw [←sum_extend,extend_ref]; exact phase_total S i n
  have law := sweep_law (fun x : Atom T n => ref_pos x) hθ hθ1 hl cs comp q (fun x => (ref_pos x).le) qt
  have he (x : Raw n) : 0 ≤ extend p x := by unfold extend; split <;> first | exact law.1 _ | rfl
  have ht := (sum_extend p).trans law.2
  have ha (x : Raw n) (hp : 0<extend p x) : 0<marginal T n x := by
    unfold extend at hp; split at hp
    next hx => exact (Finset.mem_filter.mp hx).2
    next => exact False.elim (lt_irrefl _ hp)
  have h := BDC.ScoreGain.edited_info_lower hd.le (sub_nonneg.mpr hd1.le) (by ring)
    (extend p) (marginal T n) he (marginal_nonneg _ n) ha ht (retained d P)
    (S.retained_positive hd hd1 hP letters) (Nat.cast_pos.mpr S.positive) (S.output_le hd.le hd1 hP i n)
  have klb := sequential_edit_cost q (fun x => ref_pos x) hθ hθ1 hU hl cs sep comp
  rw [weighted_extend,kl_extend] at h
  refine ⟨he, ht, ?_⟩
  exact (sub_le_sub_left (div_le_div_of_nonneg_right (add_le_add klb (le_refl (Real.log S.h))) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))) _).trans
    h

set_option maxHeartbeats 850000 in
theorem edited_block_gain {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P) (hP : Stationary P)
    (i : Fin S.h) (letters : ∀ b : Bool, 0 < mass P [b]) (L : ℕ) (hL : S.h∣L) (hG : S.G≤L)
    (J V : Word) (len : J.length=V.length) (hj : S.h∣J.length) (ne : J≠V)
    (pJ : 0<mass (S.phases i) J) (pV : 0<mass (S.phases i) V)
    (k : ℕ) {D A θ ε : ℝ} (hθ : 0≤θ) (hθ1 : θ<1) (cap : θ*mass (S.phases i) J ≤ ε*mass (S.phases i) V)
    (charge : Old S d i L D)
    (path : let n := k*(J.length+2*L)
      let s (x : Atom (S.phases i) n) := rowScore d (1-d) (retained d P) (List.ofFn x.val)
      let delta := rowScore d (1-d) (retained d P) V-rowScore d (1-d) (retained d P) J
      ∀ x z moved, Path (cells (S.phases i) k L J V) x z moved →
        s x+(moved.map (fun t => delta-A-oldCost d (J.length+2*L) t x)).sum ≤ s z) :
    let n := k*(J.length+2*L)
    let delta := rowScore d (1-d) (retained d P) V-rowScore d (1-d) (retained d P) J
    let kl := (S.C^2/S.c)/(S.c^2/S.C)*(1+ε)/Real.log 2
    let weights := editedWeights (S.phases i) k L J V θ
    (∀ x, 0 ≤ weights x) ∧ (∑ x, weights x) = 1 ∧
      mean d (S.phases i) (retained d P) n + k*(θ*mass (S.phases i) J)*(delta-A-D) ≤
        ∑ x, weights x * rowScore d (1-d) (retained d P) (List.ofFn x) ∧
      mean d (S.phases i) (retained d P) n + k*(θ*mass (S.phases i) J)*(delta-A-D-kl) - bits S.h ≤ mutualInfoBits d (1-d) weights := by
  let T := S.phases i
  let Q := retained d P
  let w := J.length+2*L
  let n := k*w
  let cs := cells T k L J V
  let q := ref T n
  let s (x : Atom T n) := rowScore d (1-d) Q (List.ofFn x.val)
  let delta := rowScore d (1-d) Q V-rowScore d (1-d) Q J
  let gain (c : Cell (Atom T n) (Word × Word)) (x : Atom T n) := delta-A-oldCost d w c x
  have hl := div_pos (sq_pos_of_pos S.lower_pos) S.upper_pos
  have hU := div_pos (sq_pos_of_pos S.upper_pos) S.lower_pos
  have comp (z) (hz : z∈cs) : Compared q θ (S.C^2/S.c) (S.c^2/S.C) ε z := by
    obtain ⟨a,b,rfl,hn,da,db⟩ := BDC.CyclicRawEdit.aligned_grid hL hj hz
    exact BDC.CyclicRawEdit.compared S i n a L b J V hn da db hL hj hG len ne pV cap
  have pm (z) (hz : z∈cs) : ∑ x ∈ z.source, q x=mass T J := by
    obtain ⟨a,b,rfl,hn,da,db⟩ := BDC.CyclicRawEdit.aligned_grid hL hj hz
    exact BDC.CyclicRawEdit.aligned_mass S i n a L b J hn da hL
  have one (z) (hz : z∈cs) : mass T J*(delta-A-D) ≤ ∑ x ∈ z.source,q x*gain z x := by
    obtain ⟨a,b,rfl,hn,da,db⟩ := BDC.CyclicRawEdit.aligned_grid hL hj hz
    have old := charge n a b J hn da db hj pJ
    have start (x : Atom T n) : ((cell T (k*(J.length+2*L)) a L J V).exterior x).1.length=a := by
      simp only [cell,outside,List.length_take,List.length_ofFn]; apply min_eq_left; omega
    simp only [gain,oldCost,start,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
    simp only [cell]; dsimp only [q]
    rw [BDC.CyclicRawEdit.aligned_mass S i n a L b J hn da hL]
    dsimp only [T,n,w] at old ⊢
    linear_combination (norm := (ring_nf; rfl)) old
  have combined : k*(mass T J*(delta-A-D)) ≤ (cs.map (fun z => ∑ x ∈ z.source,q x*gain z x)).sum := by
    rw [← cells_length T k L J V]; exact list_lower cs _ _ one
  have imp := old_word_gain q (fun x => ref_pos x) hθ hθ1 hl gain s cs (cells_separate T k L J V) comp path
  have b := swept hd hd1 S hP i letters n cs hθ hθ1 hU.le hl (cells_separate T k L J V) comp
  dsimp only at b
  obtain ⟨nonneg, total, b⟩ := b
  rw [budget _ _ _ _ _ _ _ pm,cells_length] at b
  have m : (∑ x,q x*s x)=mean d T Q n := sum_ref_stat T n (fun x => rowScore d (1-d) Q (List.ofFn x))
  rw [m] at imp
  have ch := mul_le_mul_of_nonneg_left combined hθ
  refine ⟨nonneg, total, ?_, ?_⟩
  · rw [show (∑ x, editedWeights T k L J V θ x * rowScore d (1-d) Q (List.ofFn x)) =
        ∑ x, sweep q θ cs q x * s x from weighted_extend _ _]
    dsimp only [s,delta,T,n,w,q,Q,cs] at imp ch ⊢
    linear_combination (norm := (ring_nf; rfl)) imp+ch
  dsimp only [editedWeights,s,delta,T,n,w,q,Q,cs,div_eq_mul_inv,bits] at b imp ch ⊢
  linear_combination (norm := (ring_nf; rfl)) b+imp+ch

/-- Cyclic nonattainment from actual aligned old-row cut estimates. Every
source-dependent constant is fixed before the phase-specific rare words
are chosen. The number of cells is taken to infinity for this fixed pair. -/
theorem positive_density_edits {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P) (hP : Stationary P)
    (letters : ∀ b : Bool, 0 < mass P [b]) {ε : ℝ} (he : 0 < ε) (he1 : ε < 1)
    {H : ℝ} (hH : 0≤H) (seam : ∀ i n m, S.h∣n → S.h∣m → MeanScore.seam d (S.phases i) n m ≤ H)
    (i : Fin S.h) (L : ℕ) (hL : S.h∣L) (hG : S.G≤L) {D : ℝ} (charge : Old S d i L D) :
    ∃ (J V : Word) (θ inc B : ℝ), J.length = V.length ∧ J ≠ V ∧
      0 < mass (S.phases i) J ∧ 0 < mass (S.phases i) V ∧ 0 < θ ∧ θ < 1 ∧
      θ = ε * min 1 (mass (S.phases i) V / mass (S.phases i) J) ∧
      (0 < J.length + 2 * L) ∧ (0 < inc) ∧ ∀ k : ℕ,
        let w := J.length + 2 * L
        let weights := editedWeights (S.phases i) k L J V θ
        (∀ x, 0 ≤ weights x) ∧ (∑ x, weights x) = 1 ∧
          (k*w:ℕ) * rate d P + (k:ℝ) * inc - B ≤ mutualInfoBits d (1-d) weights := by
  let Q := retained d P
  let s := rowScore d (1-d) Q
  have hQ := S.retained_positive hd hd1 hP letters
  obtain ⟨K,hK,prod⟩ := product_constant hd hd1 S hP letters
  have hk := zero_lt_one.trans_le hK
  obtain ⟨B,hpad⟩ := BDC.PatchScore.padding hd.le hd1.le Q hQ K hk prod L
  let A := 4*bits K+2*B
  let kl := (S.C^2/S.c)/(S.c^2/S.C)*(1+ε)/Real.log 2
  obtain ⟨J,V,hj,len,pJ,pV,gap⟩ := BDC.CyclicContrast.contrast hd hd1 S hP letters hQ hH seam i (max 0 (A+D+kl))
  let w := J.length+2*L
  let θ := ε*min 1 (mass (S.phases i) V/mass (S.phases i) J)
  let delta := s V-s J
  obtain ⟨hθ,hθ',cap⟩ := BDC.Variational.propensity pJ pV he he1
  have different : J≠V := by
    rintro rfl
    have := (le_max_left 0 (A+D+kl)).trans_lt gap
    simp at this
  have hw : 0 < w := by
    have lj : 0 < J.length := by
      by_contra! h
      exact different ((List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)).trans
        (List.length_eq_zero_iff.mp (by omega : V.length=0)).symm)
    dsimp [w]; omega
  have dw : S.h∣w := dvd_add hj (dvd_mul_of_dvd_right hL _)
  have net : 0 < delta-A-D-kl := by
    have hi := (le_max_right 0 (A+D+kl)).trans_lt gap
    change A+D+kl<delta at hi
    linarith
  obtain ⟨M,_,meanBound⟩ := phase_mean_bounded hd hd1 S hP letters hQ hH seam
  let increment := (θ*mass (S.phases i) J)*(delta-A-D-kl)
  have positive : 0 < increment := mul_pos (mul_pos hθ pJ) net
  refine ⟨J,V,θ,increment,M+bits S.h,len,different,pJ,pV,hθ,hθ',rfl,hw,positive,?_⟩
  intro k
  have lo := (abs_le.mp (meanBound i (k*w) (dvd_mul_of_dvd_right dw _))).1
  obtain ⟨nonneg, total, _, b⟩ := edited_block_gain hd hd1 S hP i letters L hL hG J V len hj different pJ pV k hθ.le hθ' cap charge (A:=A) (by
    dsimp only
    intro x z moved h
    have plan := BDC.Patches.realized (S.phases i) k L J V len h
    have cmp := BDC.PatchScore.compare hd.le hd1.le Q hQ K hk prod L hpad J V plan [] rfl
    simpa only [Q,A,List.nil_append,List.map_map,Function.comp_def,oldCost] using cmp)
  change mean d (S.phases i) Q (k*w) + k*(θ*mass (S.phases i) J)*(delta-A-D-kl) - bits S.h ≤ _ at b
  refine ⟨nonneg, total, ?_⟩
  change -M ≤ mean d (S.phases i) Q (k*w)-(k*w:ℕ)*rate d P at lo
  dsimp only [increment,w,θ] at b lo ⊢
  linear_combination (norm := (ring_nf; rfl)) b+lo

/-- The achieved edited mutual information is bounded by the unrestricted block maximum. -/
theorem exclusion {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P) (hP : Stationary P)
    (letters : ∀ b : Bool, 0 < mass P [b])
    {H : ℝ} (hH : 0≤H) (seam : ∀ i n m, S.h∣n → S.h∣m → MeanScore.seam d (S.phases i) n m ≤ H)
    (i : Fin S.h) (L : ℕ) (hL : S.h∣L) (hG : S.G≤L) {D : ℝ} (charge : Old S d i L D) :
    rate d P < capacity d := by
  obtain ⟨J,V,θ,increment,B,_,_,_,_,_,_,_,hw,positive,all⟩ :=
    positive_density_edits hd hd1 S hP letters (by norm_num : (0:ℝ)<1/20) (by norm_num) hH seam i L hL hG charge
  have above := BDC.Variational.grid_limit hd.le hd1.le hw (R:=rate d P) (gain:=increment) (B:=B) (by
    intro k
    obtain ⟨nonneg,total,gain⟩ := all k
    exact gain.trans (le_blockCapacity d _ ⟨_,nonneg,total⟩))
  exact (lt_add_of_pos_right _ (div_pos positive (Nat.cast_pos.mpr hw))).trans_le above

end
end BDC.CyclicVariation
