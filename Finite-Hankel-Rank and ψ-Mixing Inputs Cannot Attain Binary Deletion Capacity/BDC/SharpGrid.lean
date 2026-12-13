import BDC.EditRefinement
import BDC.SharpEdit

/-! The explicit coefficient in TIT VI.B, applied to the full supported edit sweep. -/
namespace BDC.SharpGrid
open BDC.Channel BDC.RawGrid BDC.CyclicGeometry BDC.SupportEdit BDC.EditCost
open BDC.Cylinders (Family mass)
open scoped BigOperators
noncomputable section

/-- Each cell has the same source-core mass under the original reference. Earlier
edits preserve both core marginals since those events are read in their exterior. -/
private theorem sweep_of_step {X E : Type*} [Fintype X] [DecidableEq X] [DecidableEq E]
    (p q : X → ℝ) {θ U l ε C pJ : ℝ} (hp : ∀ x, 0≤p x) (hq : ∀ x,0<q x)
    (ht : 0≤θ) (ht1 : θ<1) (hl : 0<l)
    (cs : List (Cell X E)) (sep : cs.Pairwise separate)
    (comp : ∀ c ∈ cs, Compared q θ U l ε c)
    (marginal : ∀ c ∈ cs, (∑ x ∈ c.source, p x)=∑ x ∈ c.source,q x ∧
                           (∑ x ∈ c.target, p x)=∑ x ∈ c.target,q x)
    (step : ∀ c ∈ cs, ∀ b : X→ℝ, (∀ x, 0≤b x) →
            (∑ x ∈ c.source, b x)=∑ x ∈ c.source,q x →
            (∑ x ∈ c.target, b x)=∑ x ∈ c.target,q x →
            kl (push b (editKernel c.source θ (buffers q c.target c.exterior))) q
              ≤ kl b q + C*θ*pJ) :
    kl (sweep q θ cs p) q ≤ kl p q + cs.length*(C*θ*pJ) := by
  induction cs generalizing p with
  | nil => simp [sweep]
  | cons c tail ih =>
    let T := editKernel c.source θ (buffers q c.target c.exterior)
    let p' := push p T
    obtain ⟨separateHead,separateTail⟩ := List.pairwise_cons.mp sep
    have hc := comp c (by simp)
    obtain ⟨hJ,hK⟩ := marginal c (by simp)
    have hpos : ∀ x ∈ c.source, 0 < fiberMass q c.target c.exterior (c.exterior x) :=
      fun x _ => lt_of_lt_of_le (mul_pos (mul_pos hl hc.target_pos) (total_fiber_pos q hq c.exterior x)) (hc.lower _)
    have hp' : ∀ y, 0 ≤ p' y := fun y => Finset.sum_nonneg fun x _ =>
      mul_nonneg (hp x) (edit_nonneg _ ht ht1 _ (buffers_nonneg q hq _ _) x y)
    have hm : ∀ b ∈ tail, (∑ x ∈ b.source, p' x)=∑ x ∈ b.source,q x ∧
                          (∑ x ∈ b.target, p' x)=∑ x ∈ b.target,q x := by
      intro b hb
      obtain ⟨hs,hk⟩ := marginal b (List.mem_cons_of_mem _ hb)
      exact ⟨(exterior_mass_preserved p q _ _ _ _ _ hpos (fun x y he => (separateHead b hb x y he).1)).trans hs,
             (exterior_mass_preserved p q _ _ _ _ _ hpos (fun x y he => (separateHead b hb x y he).2)).trans hk⟩
    have tailBound := ih p' hp' separateTail (fun b h => comp b (List.mem_cons_of_mem _ h)) hm
      (fun b h => step b (List.mem_cons_of_mem _ h))
    have headBound : kl p' q ≤ kl p q+C*θ*pJ := step c (by simp) p hp hJ hK
    change kl (sweep q θ tail p') q ≤ _
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,one_mul]
    linarith only [tailBound,headBound]

/-- Lift the coefficient from nats to bits and from supported atoms to raw words. -/
private theorem raw_grid_of_step (T : Family) (k L : ℕ) (J V : Word) {θ ε U l : ℝ}
    (ht : 0<θ) (te : θ≤ε) (e1 : ε<1) (hl : 0<l)
    (comp : ∀ c∈cells T k L J V, Compared (ref T _) θ U l ε c)
    (step : ∀ c ∈ cells T k L J V, ∀ b : Atom T (k*(J.length+2*L)) → ℝ,
        (∀ x, 0≤b x) → (∑ x∈c.source,b x)=∑ x∈c.source,ref T _ x →
        (∑ x∈c.target,b x)=∑ x∈c.target,ref T _ x →
        kl (push b (editKernel c.source θ (buffers (ref T _) c.target c.exterior))) (ref T _) ≤
        kl b (ref T _) + (Real.log (U/l)+Real.log ((1+ε)/(1-ε)))*θ*mass T J) :
    EditRefinement.gridCost T k L J V θ ≤
      k*(Real.log (U/l)/Real.log 2+Real.log ((1+ε)/(1-ε))/Real.log 2)*θ*mass T J := by
  dsimp only [EditRefinement.gridCost]
  rw [kl_extend]
  have raw := sweep_of_step (ref T _) (ref T _) (fun x=>(ref_pos x).le)
    (fun x=>ref_pos x) ht.le (te.trans_lt e1) hl _ (cells_separate ..) comp (fun _ _=>⟨rfl,rfl⟩) step
  have self (n : ℕ) : kl (ref T n) (ref T n)=0 := by simp [kl]
  rw [self,zero_add,cells_length] at raw
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  calc
    _ ≤ _ := raw
    _ = _ := by field_simp

/-- For the actual sequentially edited, supported raw law in a cyclic phase,
the cost in bits is at most k θ P(J) times C₀+log₂((1+ε)/(1−ε)).
Here C₀ is the uniform log-odds comparison provided by the buffered cylinders. -/
theorem phase_grid {P : Family} (S : System P) (i : Fin S.h) {L : ℕ}
    (divL : S.h∣L) (hL : S.G≤L) {ε : ℝ} (ep : 0<ε) (et : ε<1)
    (k : ℕ) (J V : Word) (len : J.length=V.length) (ne : J≠V)
    (dj : S.h∣J.length) (jp : 0<mass (S.phases i) J) (vp : 0<mass (S.phases i) V) :
    let T := S.phases i
    let θ := ε*min 1 (mass T V/mass T J)
    let C₀ := Real.log ((S.C^2/S.c)/(S.c^2/S.C))/Real.log 2
    EditRefinement.gridCost T k L J V θ ≤
      k*(C₀+Real.log ((1+ε)/(1-ε))/Real.log 2)*θ*mass T J := by
  let T := S.phases i
  let θ := ε*min 1 (mass T V/mass T J)
  obtain ⟨ht,_,cap⟩ := Variational.propensity jp vp ep et
  have te : θ≤ε := mul_le_of_le_one_right ep.le (min_le_left ..)
  have hu := div_pos (sq_pos_of_pos S.upper_pos) S.lower_pos
  have hl := div_pos (sq_pos_of_pos S.lower_pos) S.upper_pos
  have comp : ∀ c ∈ cells T k L J V, Compared (ref T _) θ (S.C^2/S.c) (S.c^2/S.C) ε c := by
    intro c hc
    obtain ⟨a,b,rfl,hn,ha,hb⟩ := CyclicRawEdit.aligned_grid divL dj hc
    exact CyclicRawEdit.compared S i _ a L b J V hn ha hb divL dj hL len ne vp cap
  apply raw_grid_of_step T k L J V ht te et hl comp
  intro c hc b hp hJ hV
  obtain ⟨a,b',eq,hn,ha,_⟩ := CyclicRawEdit.aligned_grid divL dj hc
  have actual : (∑ x∈c.source,ref T _ x)=mass T J := by
    rw [eq]
    exact CyclicRawEdit.aligned_mass S i _ a L b' J hn ha divL
  have C := comp c hc
  have jpos : 0<∑ x∈c.source,ref T _ x := actual ▸ jp
  have cost := SharpEdit.buffered b _ c.source c.target C.disjoint c.exterior hp (fun x=>ref_pos x)
    ht te et hu hl jpos C.target_pos C.cap hJ hV C.upper C.lower
  calc _ ≤ _ := cost
       _ = _ := by rw [actual]

end
end BDC.SharpGrid
