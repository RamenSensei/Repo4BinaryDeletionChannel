import BDC.Source

/-! The largest and smallest separated word ratios. If each fixed ratio times
each sufficiently distant ratio remains between the same two extrema (up to
arbitrarily small error), the distant ratios converge uniformly to one. -/
namespace BDC.BradleyExtrema

open BDC.Cylinders BDC.Source Set
noncomputable section

def ratio (P : Family) (j : ℕ) (u v : Word) : ℝ := joint P j u v / (mass P u * mass P v)

def ratios (P : Family) (g : ℕ) : Set ℝ :=
  {r | ∃ j ≥ g, ∃ u v, 0 < mass P u * mass P v ∧ r = ratio P j u v}

private theorem nonempty (P : Family) (hP : Stationary P) (g : ℕ) : (ratios P g).Nonempty :=
  ⟨_,g,le_rfl,[],[],by rw [hP.1];norm_num,rfl⟩

private theorem bounds_iff {P : Family} {g : ℕ} {a b : ℝ} (h : ProductBounds P g a b)
    (l U : ℝ) : ProductBounds P g l U ↔ ∀ r ∈ ratios P g, l ≤ r ∧ r ≤ U := by
  constructor
  · intro test r ⟨j,hj,u,v,pos,eq⟩
    rw [eq,ratio]
    obtain ⟨lo,hi⟩ := test j hj u v
    exact ⟨(le_div_iff₀ pos).mpr (by linarith only [lo,mul_assoc l (mass P u) (mass P v)]),
      (div_le_iff₀ pos).mpr (by linarith only [hi,mul_assoc U (mass P u) (mass P v)])⟩
  · intro test j hj u v
    by_cases pos : 0 < mass P u * mass P v
    · have h' := test _ ⟨j,hj,u,v,pos,rfl⟩
      exact ⟨by rw [mul_assoc];exact (le_div_iff₀ pos).mp h'.1,
        by rw [mul_assoc];exact (div_le_iff₀ pos).mp h'.2⟩
    · have zero := le_antisymm (le_of_not_gt pos) (mul_nonneg (P u).property.1 (P v).property.1)
      obtain ⟨lo,hi⟩ := h j hj u v
      simp only [mul_assoc,zero,mul_zero] at lo hi ⊢
      exact ⟨lo,hi⟩

theorem sharp {P : Family} (st : Stationary P) {g : ℕ} {c C : ℝ}
    (hc : 0<c) (h : ProductBounds P g c C) :
    0 < sInf (ratios P g) ∧ sInf (ratios P g) ≤ sSup (ratios P g) ∧
    ProductBounds P g (sInf (ratios P g)) (sSup (ratios P g)) := by
  have b := (bounds_iff h c C).mp h
  have ne := nonempty P st g
  have lo : BddBelow (ratios P g) := ⟨c,fun r hr => (b r hr).1⟩
  have hi : BddAbove (ratios P g) := ⟨C,fun r hr => (b r hr).2⟩
  exact ⟨hc.trans_le (le_csInf ne (fun r hr => (b r hr).1)),csInf_le_csSup ne lo hi,
    (bounds_iff h _ _).mpr (fun r hr => ⟨csInf_le lo hr,le_csSup hi hr⟩)⟩

/-- Stability at both extrema forces the full, uniform ψ condition. -/
theorem mixing_of_stability {P : Family} (st : Stationary P) {g : ℕ} {c C : ℝ}
    (hc : 0<c) (h : ProductBounds P g c C)
    (stable : ∀ r ∈ ratios P g, ∀ δ : ℝ, 0<δ → ∃ G, ∀ z ∈ ratios P G,
      sInf (ratios P g)-δ ≤ z*r ∧ z*r ≤ sSup (ratios P g)+δ) : PsiMixing P := by
  let S := ratios P g
  let a := sInf S
  let b := sSup S
  have ⟨ha,hab,bounds⟩ := sharp st hc h
  change 0<a at ha
  change a≤b at hab
  have hb : 0<b := ha.trans_le hab
  have rr := (bounds_iff h a b).mp bounds
  have ne := nonempty P st g
  intro ε he
  let e := min ε (1/2)
  have ep : 0<e := lt_min he (by norm_num)
  have e1 : 0<1-e := by have : e≤1/2 := min_le_right ..; linarith
  have eε : e≤ε := min_le_left .. 
  obtain ⟨r,hr,rlarge⟩ : ∃ r ∈ S, b/(1+e)<r := by
    by_contra! contra
    have ub := csSup_le ne contra
    have lt : b/(1+e)<b := (div_lt_iff₀ (by linarith)).mpr (by nlinarith [mul_pos hb ep])
    exact (not_lt_of_ge ub) lt
  obtain ⟨s,hs,ssmall⟩ : ∃ s ∈ S, s<a/(1-e) := by
    by_contra! contra
    have lb := le_csInf ne contra
    have lt : a<a/(1-e) := (lt_div_iff₀ e1).mpr (by nlinarith [mul_pos ha ep])
    exact (not_lt_of_ge lb) lt
  have rp : 0<r := ha.trans_le (rr r hr).1
  have sp : 0<s := ha.trans_le (rr s hs).1
  have du : 0 < ((1+e)*r-b)/2 := by
    have := (div_lt_iff₀ (by linarith : 0<1+e)).mp rlarge; nlinarith
  have dl : 0 < (a-(1-e)*s)/2 := by
    have := (lt_div_iff₀ e1).mp ssmall; nlinarith
  obtain ⟨G,up⟩ := stable r hr _ du
  obtain ⟨H,low⟩ := stable s hs _ dl
  let N := max g (max G H)
  have gN : g≤N := le_max_left .. 
  have GN : G≤N := (le_max_left ..).trans (le_max_right ..)
  have HN : H≤N := (le_max_right ..).trans (le_max_right ..)
  have hN : ProductBounds P N c C := fun j hj => h j (gN.trans hj)
  refine ⟨N,(bounds_iff hN _ _).mpr ?_⟩
  rintro z ⟨j,hj,u,v,p,eq⟩
  have upper := (up z ⟨j,GN.trans hj,u,v,p,eq⟩).2
  have lower := (low z ⟨j,HN.trans hj,u,v,p,eq⟩).1
  change z*r≤b+_ at upper
  change a-_≤z*s at lower
  have U : z ≤ 1+e := le_of_mul_le_mul_right (by linarith only [upper,du] : z*r≤(1+e)*r) rp
  have D : 1-e ≤ z := le_of_mul_le_mul_right (by linarith only [lower,dl] : (1-e)*s≤z*s) sp
  exact ⟨by linarith, by linarith⟩

end
end BDC.BradleyExtrema
