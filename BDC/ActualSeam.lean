import BDC.CountTail
import BDC.MaskedSide
import BDC.RealProbe

/-! Composition of the genuine and false tests with actual retained endpoints. -/
namespace BDC.ActualSeam
open BDC.Channel BDC.Information BDC.Localization BDC.MaskWindow BDC.Probe BDC.Cuts
open BDC.Source BDC.Rate
open BDC.Cylinders (Stationary Family)

private noncomputable def hit (p : Prop) : ℝ := @ite ℝ p (Classical.propDecidable _) 1 0

theorem raw_sites {n : Nat} (x u : Raw n) : raw (sites x u) = List.ofFn x := by
  simp [raw,sites,List.map_ofFn,Function.comp_def]

theorem empty_rejected {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (hdr : d+r=1)
    (Q : Word → ℝ) (h0 : Q []=1) (m : Nat) (hm : 0<m) (w : Word) : ¬Passes d r 1 Q m w [] := by
  have cmp : row d r w [] ≤ 1 := by
    unfold row
    exact (expect_mono d r hd hr w _ (fun _ => 1) (fun y => by split <;> norm_num)).trans_eq
      (expect_const d r hdr _ _)
  have he : 1 < Real.exp (m:ℝ) := Real.one_lt_exp_iff.mpr (by exact_mod_cast hm)
  unfold Passes; rw [h0,mul_one,mul_one]; linarith

noncomputable def genuineBad (d r : ℝ) (hr : 0 ≤ r) (Q : Word → ℝ)
    (t A J : Nat) (s : Sites) : Prop :=
  let z := truth r t A s
  let p := plan d r 1 hr Q t A (raw s) (trace s)
  ¬(z.left J < z.right J ∧ p.test J (fragment p.trace (z.right J) (z.right J-z.left J)) = true)

theorem genuine_in_window {d r : ℝ} (hd : 0 ≤ d) (hr : 0<r) (hdr : d+r=1)
    (Q : Word → ℝ) (h0 : Q []=1) (t A J : Nat) (hpos : 0<blocks A J)
    (hJ : J ≤ initialRadius r t) (hj : 0<J) (s : Sites) :
    genuineBad d r hr.le Q t A J s ↔
      let sub := (s.drop (startRaw r t A J)).take (width A J)
      ¬Passes d r 1 Q (blocks A J) (raw sub) (trace sub) := by
  have hr1 : r ≤ 1 := by linarith
  have fit := probe_fits hr hr1 t A J hJ hj
  have a : startRaw r t A J ≤ endRaw r t J := Nat.sub_le ..
  have b : endRaw r t J-startRaw r t A J = width A J := by dsimp [startRaw,endRaw]; omega
  have c : startRaw r t A J + width A J = endRaw r t J := by omega
  let sub := (s.drop (startRaw r t A J)).take (width A J)
  have frag : fragment (trace s) (cnt s (endRaw r t J)) (cnt s (endRaw r t J)-cnt s (startRaw r t A J))
      = trace sub := by rw [true_fragment s a,b]
  have rawEq : ((raw s).drop (startRaw r t A J)).take (width A J) = raw sub := by
    simp [raw,sub]
  have cntEq := count_append s (startRaw r t A J) (width A J)
  rw [c] at cntEq
  simp only [genuineBad,truth,plan,frag,decide_eq_true_eq]
  rw [rawEq]
  apply not_congr; constructor
  · exact And.right
  · intro pass
    refine ⟨?_,pass⟩
    by_contra! h
    have e : trace sub = [] := List.length_eq_zero_iff.mp (by dsimp [sub]; omega)
    rw [e] at pass
    exact empty_rejected hd hr.le hdr Q h0 _ hpos _ pass

/-- Conversion from a block-count exponent to a uniform radius exponent. -/
theorem geometric_blocks (A : Nat) (hA : 0<A) (q : ℝ) (hq : 0<q) (hq1 : q<1) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧ ∀ J, q^(blocks A J) ≤ (1/q)*ρ^J := by
  let k := 8*A
  have hk : 0 < k := by dsimp [k]; omega
  let ρ := q^((k:ℝ)⁻¹)
  have hp : 0 < ρ := Real.rpow_pos_of_pos hq _
  have hu : ρ < 1 := Real.rpow_lt_one hq.le hq1 (by positivity)
  have eq : ρ^k=q := Real.rpow_inv_natCast_pow hq.le (by omega)
  refine ⟨ρ,hp,hu,fun J => ?_⟩
  have rem : J%k < k := Nat.mod_lt _ hk
  have hh : J ≤ k*(J/k+1) := by have q := Nat.mod_add_div J k; rw [Nat.mul_add,Nat.mul_one]; omega
  have h := pow_le_pow_of_le_one hp.le hu.le hh
  rw [pow_mul,eq,pow_succ] at h
  change q^(J/k) ≤ _
  have h := (le_div_iff₀ hq).mpr h
  simpa [div_eq_mul_inv,mul_comm (q⁻¹) _] using h

/-- A fixed real-probe reliability theorem transfers to any active stage on
any finite input window. The hidden output endpoints are used only in the proof. -/
theorem genuine_stage {d r : ℝ} (hd : 0 ≤ d) (hr : 0<r) (hdr : d+r=1)
    (P : Family) (hP : Stationary P) (Q : Word → ℝ) (h0 : Q []=1)
    (A : Nat) (hA : 0<A) (B q : ℝ) (hB : 0≤B) (hq : 0<q) (hq1 : q<1)
    (reliability : ∀ m, (∑ x : Raw (m*A), marginal P (m*A) x *
      expect d r (List.ofFn x) (fun y => @ite ℝ (Passes d r 1 Q m (List.ofFn x) y)
        (Classical.propDecidable _) 0 1)) ≤ B*q^m) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧ ∀ (n t J : Nat), t ≤ n → 8*A ≤ J → J ≤ initialRadius r t →
      mass (maskLaw (marginal P n) d r) (fun z => genuineBad d r hr.le Q t A J (sites z.1 z.2)) ≤
        (B*(1/q))*ρ^J := by
  classical
  obtain ⟨ρ,hρ,hu,geo⟩ := geometric_blocks A hA q hq hq1
  refine ⟨ρ,hρ,hu,fun n t J ht hj hJ => ?_⟩
  have jm : 0 < blocks A J := Nat.div_pos hj (by omega)
  have fit := probe_fits hr (by linarith) t A J hJ (by omega)
  have b : startRaw r t A J + width A J ≤ n := by dsimp [startRaw,endRaw]; omega
  let m := blocks A J
  let F (s : Sites) := hit (¬Passes d r 1 Q m (raw s) (trace s))
  have g : (fun s => hit (genuineBad d r hr.le Q t A J s)) =
      (fun s => F ((s.drop (startRaw r t A J)).take (width A J))) := by
    funext s; exact congrArg hit (propext (genuine_in_window hd hr hdr Q h0 t A J jm hJ (by omega) s))
  rw [event_mass d r P (genuineBad d r hr.le Q t A J)]
  change E d r P n (fun s => hit (genuineBad d r hr.le Q t A J s)) ≤ _
  rw [g,subwindow d r hdr P hP n _ _ b F]
  have e : width A J = m*A := Nat.mul_comm _ _
  rw [e]
  have rel := reliability m
  have law (x : Raw (m*A)) : maskAvg d r x F =
      expect d r (List.ofFn x) (fun y => @ite ℝ (Passes d r 1 Q m (List.ofFn x) y)
        (Classical.propDecidable _) 0 1) := by
    unfold maskAvg; simp only [F,raw_sites,hit,ite_not]
    exact mask_dot d r x (fun y => @ite ℝ (Passes d r 1 Q m (List.ofFn x) y) (Classical.propDecidable _) 0 1)
  simp only [E,law]
  exact rel.trans ((mul_le_mul_of_nonneg_left (geo J) hB).trans_eq (by ring))

end BDC.ActualSeam
