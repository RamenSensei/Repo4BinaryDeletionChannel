import BDC.ScanExterior
import BDC.SeamLaw

/-! TIT V.3–4 and VI.A on the original stationary source. -/
namespace BDC.SeamBound
open BDC.Channel BDC.Information BDC.Localization BDC.MaskWindow BDC.Probe BDC.Cuts
open BDC.Source BDC.Rate BDC.ActualSeam BDC.ScanExterior BDC.SeamLaw BDC.CountTail
open BDC.Cylinders (Stationary Family)
open BDC.Thinning (retained)

private theorem union3 {Ω : Type*} [Fintype Ω] (ω : Ω → ℝ) (hw : ∀ x, 0≤ω x)
    (f a b c : Ω → Prop) (h : ∀ x, f x → a x ∨ b x ∨ c x) :
    mass ω f ≤ mass ω a + mass ω b + mass ω c := by
  classical
  unfold mass
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro x _
  by_cases hf : f x
  · rcases h x hf with ha|hb|hc <;> simp only [hf, *, if_true] <;> split_ifs <;> linarith [hw x]
  · simp only [hf,if_false]; split_ifs <;> linarith [hw x]

noncomputable def actualPlan (d : ℝ) (hd1 : d ≤ 1) (P : Family) (t A : Nat) (s : Sites) :=
  plan d (1-d) 1 (sub_nonneg.mpr hd1) (retained d P) t A (raw s) (trace s)

/-- Reliability of the actual unmarked full-probe likelihood threshold. -/
def Genuine (d : ℝ) (P : Family) : Prop :=
  ∃ (A : Nat) (B ρ : ℝ), 0<A ∧ 0<B ∧ 0<ρ ∧ ρ<1 ∧ ∀ m,
    (∑ x : Raw (m*A), marginal P (m*A) x *
      expect d (1-d) (List.ofFn x) (fun y =>
        @ite ℝ (Passes d (1-d) 1 (retained d P) m (List.ofFn x) y) (Classical.propDecidable _) 0 1)) ≤ B*ρ^m

def Stages (d : ℝ) (hd1 : d ≤ 1) (P : Family) : Prop :=
    ∃ (A : Nat) (B ρ : ℝ), 0<A ∧ 0<B ∧ 0<ρ ∧ ρ<1 ∧ ∀ (n t : Nat), t≤n →
      (mass (maskLaw (marginal P n) d (1-d)) (fun z =>
        ¬Close (initialCenter (1-d) t) (cnt (sites z.1 z.2) t) (initialRadius (1-d) t)) ≤ 2*ρ^t) ∧
      ∀ J : Nat, 8*A < J → J ≤ initialRadius (1-d) t →
        mass (maskLaw (marginal P n) d (1-d)) (fun z =>
          Bad (actualPlan d hd1 P t A (sites z.1 z.2)) (truth (1-d) t A (sites z.1 z.2)) J) ≤ B*ρ^J

/-- The scan uses the genuine-probe law, two finite-exterior tests, and its
binomial count estimates on the actual independent deletion masks. -/
theorem stages_of_tests {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family) (hP : Stationary P)
    (reliable : Genuine d P) (falseTests : FalseTests d P) : Stages d hd1.le P := by
  let Q := retained d P
  obtain ⟨Q',hQ',hq'⟩ := BDC.Thinning.retainedFamily_exists hd.le hd1 P hP
  have h0 : Q []=1 := (hq' []).symm.trans hQ'.1
  obtain ⟨A,b,q,hA,hb,hq,hq1,good⟩ := reliable
  have hr := sub_pos.mpr hd1
  obtain ⟨qG,gpos,gu,bG⟩ := genuine_stage hd.le hr (by ring) P hP Q h0 A hA b q hb.le hq hq1 good
  obtain ⟨Bf,qF,hBf,fpos,fu,bF⟩ := exterior_of_tests hd hd1 P hP falseTests A hA
  obtain ⟨qC,cpos,cu,bC⟩ := localization_counts hd.le hr (by ring) P hP
  let ρ := max qC (max qG qF)
  have rC : qC ≤ ρ := le_max_left .. 
  have rG : qG ≤ ρ := (le_max_left ..).trans (le_max_right ..)
  have rF : qF ≤ ρ := (le_max_right ..).trans (le_max_right ..)
  refine ⟨A,2+b*(1/q)+Bf,ρ,hA,by positivity,cpos.trans_le rC,max_lt cu (max_lt gu fu),
    fun n t ht => ⟨(bC n t ht).1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cpos.le rC t) (by norm_num)),?_⟩⟩
  intro J hJ hj
  let w := maskLaw (marginal P n) d (1-d)
  let s (z : Raw n × Raw n) := sites z.1 z.2
  let drift (z : Raw n × Raw n) :=
    let zz := truth (1-d) t A (s z)
    let gg := (actualPlan d hd1.le P t A (s z)).gap J
    ¬(8*(zz.cut-zz.right J) ≤ gg.lo+J ∧ gg.hi ≤ 8*(zz.cut-zz.right J)+J)
  let err (z : Raw n × Raw n) := genuineBad d (1-d) hr.le Q t A J (s z)
  let fake (z : Raw n × Raw n) := ext d hr.le Q t A J (s z)
  have uu := union3 w (law_nonneg hd.le hr.le P n) _ drift err fake (fun z h => by
    change Bad (actualPlan d hd1.le P t A (s z)) (truth (1-d) t A (s z)) J at h
    unfold Bad at h
    change ¬(_ ∧ _) ∨ ¬(_ ∧ _) ∨ _ 
    tauto)
  have dd : mass w drift ≤ 2*qC^J := (bC n t ht).2 J (by omega) hj
  have ee : mass w err ≤ (b*(1/q))*qG^J := bG n t J ht (by omega) hj
  have ff : mass w fake ≤ Bf*qF^J := bF n t J ht (by omega) hj
  refine uu.trans ?_
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cpos.le rC J) (show (0:ℝ)≤2 by norm_num)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ gpos.le rG J) (show 0≤b*(1/q) by positivity)
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ fpos.le rF J) hBf.le
  linarith

/-- Uniform exponential bound for every active primitive and the initial scan
center, proved for the ordinary stationary input and independent deletion masks. -/
theorem stage_bounds {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family) (hP : Stationary P)
    (g : Nat) {c C : ℝ} (hc : 0<c) (hc1 : c≤1) (hC : 1≤C) (bounds : ProductBounds P g c C)
    (letters : ∀ b : Bool, 0 < BDC.Cylinders.mass P [b]) (hRate : 0 < rate d P) :
    Stages d hd1.le P := by
  let Q := retained d P
  have Cpos : 0<C := zero_lt_one.trans_le hC
  obtain ⟨Q',hQ',hq'⟩ := BDC.Thinning.retainedFamily_exists hd.le hd1 P hP
  have h0 : Q []=1 := (hq' []).symm.trans hQ'.1
  have hcons (w : Word) : Q (w++[false])+Q (w++[true])=Q w := by
    simp only [Q,← hq']; exact (hQ'.2.2 w).symm
  obtain ⟨_,K,_,hK,hprod⟩ := BDC.Thinning.retained_product hd hd1 P hP g hc Cpos bounds letters
  obtain ⟨A,b,q,hA,hb,hq,hq1,good⟩ := real_probe hd hd1 P hP bounds hc hc1 hC hRate Q
    (BDC.ScoreGain.retained_positive hd hd1 P hP g hc Cpos bounds letters) h0 hcons K hK
    (fun x y => (hprod x y).2)
  exact stages_of_tests hd hd1 P hP ⟨A,b,q,hA,hb,hq,hq1,good⟩
    ⟨fixed_left_false hd hd1 P hP g hc Cpos bounds letters,fixed_false_test hd hd1 P hP g hc Cpos bounds letters⟩

theorem seam_of_stages {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family) (hP : Stationary P)
    (stages : Stages d hd1.le P) :
    ∃ D : ℝ, 0≤D ∧ ∀ n m, BDC.MeanScore.seam d P n m ≤ D := by
  obtain ⟨A,B,ρ,_,hb,hρ,hu,stage⟩ := stages
  let D := Real.log 3 / Real.log 2 + ((8*A:Nat) + 7*(2+B/(1-ρ))/(1-ρ))
  have pos : 0 ≤ D := by
    dsimp [D]
    have h1 : 0<1-ρ := by linarith
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have h3 := Real.log_pos (by norm_num : (1:ℝ)<3)
    positivity
  refine ⟨D,pos,fun n m => ?_⟩
  rw [← original_seam d hd.le hd1.le]
  let obs := observe (n+m)
  let f (z : Raw (n+m) × BDC.Subadditivity.Out (n+m)) :=
    plan d (1-d) 1 (sub_nonneg.mpr hd1.le) (retained d P) n A (List.ofFn z.1)
      (BDC.Subadditivity.word (n+m) z.2)
  let z (x : Raw (n+m) × Raw (n+m)) := truth (1-d) n A (sites x.1 x.2)
  have eq (x : Raw (n+m) × Raw (n+m)) : f (obs x) = actualPlan d hd1.le P n A (sites x.1 x.2) := by
    simp only [f,obs,observe_word,actualPlan,raw_sites]; rfl
  have h := stage (n+m) n (by omega)
  apply old_cut_entropy_bound (maskLaw (marginal P (n+m)) d (1-d)) (law_nonneg hd.le (by linarith) P _)
    (law_total (by ring) P hP _) obs f z n (8*A) (initialRadius (1-d) n) (initialCenter (1-d) n)
    (center_in_range (by linarith) (by linarith) n) _ (A:=2) (B:=B) (ρ:=ρ) (by norm_num) hb.le hρ.le hu h.1
  · intro j hj hj'; simp only [eq]; exact h.2 j hj hj'
  · intro x; rw [eq]; exact geometry d (1-d) 1 (by linarith) (by linarith) (retained d P) n A (8*A) _

/-- Uniform old cut entropy H(N_t | X,Y) from TIT V.4, with Y the ordinary
unmarked trace. The bound also controls the exact defect term used in VI.A. -/
theorem uniform_seam {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family) (hP : Stationary P)
    (g : Nat) {c C : ℝ} (hc : 0<c) (hc1 : c≤1) (hC : 1≤C) (bounds : ProductBounds P g c C)
    (letters : ∀ b : Bool, 0 < BDC.Cylinders.mass P [b]) (hRate : 0 < rate d P) :
    ∃ D : ℝ, 0≤D ∧ ∀ n m, BDC.MeanScore.seam d P n m ≤ D := by
  exact seam_of_stages hd hd1 P hP (stage_bounds hd hd1 P hP g hc hc1 hC bounds letters hRate)

end BDC.SeamBound
