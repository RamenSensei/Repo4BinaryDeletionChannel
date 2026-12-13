import BDC.AlignedLaw
import BDC.FiniteMixing

/-! TIT §VII.B. The actual conditional bit laws on finite tail phases satisfy
uniform relative upper and lower bounds on all block-aligned cylinders. -/
namespace BDC.PhaseRelative
open BDC.PathLaw BDC.PathJoint BDC.Cylinders BDC.Source BDC.InvariantRank BDC.ConditionalRank
open BDC.TailPartition BDC.PhaseCycle BDC.PhaseMixing BDC.AlignedLaw MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology
noncomputable section

def gap (p j : ℕ) (z : Fin (p*j) → Bool) : Words p :=
  ⟨List.ofFn z,by simp only [List.length_ofFn]; exact dvd_mul_right p j⟩

def separated (ν : Measure Path) {p : ℕ} (j : ℕ) (u v : Words p) :=
  ∑ z : Fin (p*j) → Bool, H ν (cat u (gap p j z)) v

def defect (ν : Measure Path) {p : ℕ} (j : ℕ) (u v : Words p) :=
  separated ν j u v - weight ν u * weight ν v

theorem separated_eq (ν : Measure Path) [IsProbabilityMeasure ν] {p : ℕ} (j : ℕ) (u v : Words p) :
    separated ν j u v = ν.real (wordAtom u.val ∩ shift^[u.val.length+p*j] ⁻¹' wordAtom v.val) :=
  joint_eq_event ν (p*j) u.val v.val

private theorem fixed_pair (μ : Measure Path) [IsProbabilityMeasure μ] (pres : MeasurePreserving shift μ μ)
    {F : Finset (Set Path)} (hF : Atoms μ F) (i : F) (p : ℕ) (hp : 0 < p)
    (period : shift^[p] ⁻¹' i.val =ᵐ[μ] i.val) (u v : Words p) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, |defect (cond μ i.val) j u v| ≤ δ := by
  let : IsProbabilityMeasure (cond μ i.val) := cond_isProbabilityMeasure (hF.piece _ i.2).positive
  obtain ⟨a,ha⟩ := u.2
  obtain ⟨n,hn⟩ := phase_mixing μ pres hF i p hp period (wordAtom u.val) δ hd
  refine eventually_atTop.mpr ⟨n,fun j hj => ?_⟩
  have bound := hn (a+j) (hj.trans (Nat.le_add_left _ _)) (wordAtom v.val) (measurable_wordAtom _)
  rw [defect,separated_eq,ha,← Nat.mul_add]
  exact bound.le

private theorem defect_col (ν : Measure Path) {p n : ℕ} (c : Fin n → Words p) (W : Words p → Fin n → ℝ)
    (pair : ∀ u v, H ν u v = ∑ i, H ν u (c i) * W v i) (j : ℕ) (u v : Words p) :
    defect ν j u v = ∑ i, defect ν j u (c i) * W v i := by
  have J : separated ν j u v = ∑ i, separated ν j u (c i) * W v i := by
    unfold separated
    conv_lhs => arg 2; ext z; rw [pair (cat u (gap p j z)) v]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  have V : weight ν v = ∑ i, weight ν (c i) * W v i := by simpa [H,weight,cat,empty] using pair (empty p) v
  simp only [defect,J,V,Finset.mul_sum,sub_mul,Finset.sum_sub_distrib,mul_assoc]

private theorem assocH (ν : Measure Path) {p : ℕ} (u z v : Words p) :
    H ν (cat u z) v = H ν u (cat z v) := by simp [H,weight,cat,List.append_assoc]

private theorem defect_row (ν : Measure Path) {p m : ℕ} (r : Fin m → Words p) (W : Words p → Fin m → ℝ)
    (pair : ∀ u v, H ν u v = ∑ i, H ν (r i) v * W u i) (j : ℕ) (u v : Words p) :
    defect ν j u v = ∑ i, defect ν j (r i) v * W u i := by
  have J : separated ν j u v = ∑ i, separated ν j (r i) v * W u i := by
    unfold separated
    conv_lhs => arg 2; ext z; rw [assocH, pair u (cat (gap p j z) v)]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul,assocH]
  have U : weight ν u = ∑ i, weight ν (r i) * W u i := by simpa [H,weight,cat,empty] using pair u (empty p)
  simp only [defect,J,U,Finset.sum_mul,sub_mul,Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem sum_bound {n : ℕ} (e w B : Fin n → ℝ) (t p : ℝ)
    (he : ∀ i, |e i| ≤ t) (hw : ∀ i, |w i| ≤ B i * p) :
    |∑ i, e i * w i| ≤ t * (∑ i, B i) * p := by
  calc
    _ ≤ ∑ i, |e i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, t * (B i * p) := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (he i) (hw i) (abs_nonneg _) ((abs_nonneg _).trans (he i))
    _ = _ := by simp [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-- ψ-mixing of the p-block process, expressed on its word atoms. Gap and both
word lengths are multiples of the phase period. -/
def Psi (ν : Measure Path) (p : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : ℕ, ∀ j ≥ g, ∀ u v : Words p,
    |separated ν j u v - weight ν u * weight ν v| ≤ ε * weight ν u * weight ν v

theorem phase_psi (P : Family) (s : ℕ) (hs : MinorsVanish s P)
    (μ : Measure Path) [IsProbabilityMeasure μ] (hm : ∀ n, Matches P n μ) (pres : MeasurePreserving shift μ μ)
    {F : Finset (Set Path)} (atoms : Atoms μ F) (i : F) (p : ℕ) (hp : 0 < p)
    (period : shift^[p] ⁻¹' i.val =ᵐ[μ] i.val) : Psi (cond μ i.val) p := by
  let ν := cond μ i.val
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure (atoms.piece _ i.2).positive
  have hE := TailRank.tail_measurable (atoms.piece _ i.2).tail
  have st := conditional_preserving pres hE p period
  have fin := finite_rows P s hs μ hm pres i.val hE p period
  let h := H ν (p := p)
  obtain ⟨m,r,ru,B,_,rb,rpair⟩ := WindowCoords.coordinates h (weight ν)
    (fun u v => (marginal_bound ν p st u v).1) fin
  have flip := WindowCoords.finite_flip h r ru rpair
  obtain ⟨n,c,cv,C,_,cb,cpair⟩ := WindowCoords.coordinates (Function.swap h) (weight ν)
    (fun v u => (marginal_bound ν p st u v).2) flip
  intro ε he
  let scale := max 1 ((∑ k, B k) * (∑ l, C l))
  have pos : 0 < scale := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let δ := ε / scale
  have hδ : 0 < δ := div_pos he pos
  have eventual : ∀ᶠ j : ℕ in atTop, ∀ k : Fin m, ∀ l : Fin n, |defect ν j (r k) (c l)| ≤ δ :=
    Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr fun l =>
      fixed_pair μ pres atoms i p hp period _ _ δ hδ
  obtain ⟨g,hg⟩ := eventually_atTop.mp eventual
  refine ⟨g,fun j hj u v => ?_⟩
  have colbound (l : Fin n) : |defect ν j u (c l)| ≤ δ * (∑ k, B k) * weight ν u := by
    rw [defect_row ν r ru rpair]
    exact sum_bound _ _ _ _ _ (fun k => hg j hj k l) (rb u)
  change |defect ν j u v| ≤ _
  rw [defect_col ν c cv (fun u v => cpair v u)]
  apply (sum_bound _ _ _ _ _ colbound (cb v)).trans
  have hscale : δ * ((∑ k, B k) * (∑ l, C l)) ≤ ε := by
    exact (mul_le_mul_of_nonneg_left (le_max_right ..) hδ.le).trans_eq (div_mul_cancel₀ ε pos.ne')
  calc
    _ = (δ * ((∑ k, B k) * (∑ l, C l))) * weight ν u * weight ν v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale measureReal_nonneg) measureReal_nonneg

/-- Finite rank yields a finite phase permutation with ψ-mixing on each aligned
conditional process. -/
theorem finite_rank_phases (P : Family) (hp : Stationary P) (s : ℕ) (hs : MinorsVanish s P)
    (μ : Measure Path) [IsProbabilityMeasure μ] (hm : ∀ n, Matches P n μ) :
    ∃ (F : Finset (Set Path)) (π : Equiv.Perm F) (p : ℕ), F.card ≤ s ∧ Atoms μ F ∧ 0 < p ∧
      (∀ i : F, i.val =ᵐ[μ] shift ⁻¹' (π i).val) ∧
      (∀ i : F, IsProbabilityMeasure (cond μ i.val) ∧
        MeasurePreserving shift^[p] (cond μ i.val) (cond μ i.val) ∧ Psi (cond μ i.val) p) := by
  let pres := measurePreserving_shift P hp μ hm
  obtain ⟨F,bound,atoms⟩ := exists_tail_atoms P s hs μ hm
  obtain ⟨π,hπ⟩ := exists_phase_permutation pres atoms
  obtain ⟨p,hp',fixed⟩ := common_period pres π hπ
  exact ⟨F,π,p,bound,atoms,hp',hπ,fun i => ⟨cond_isProbabilityMeasure (atoms.piece _ i.2).positive,
    conditional_preserving pres (TailRank.tail_measurable (atoms.piece _ i.2).tail) p (fixed i),
    phase_psi P s hs μ hm pres atoms i p hp' (fixed i)⟩⟩

end
end BDC.PhaseRelative
