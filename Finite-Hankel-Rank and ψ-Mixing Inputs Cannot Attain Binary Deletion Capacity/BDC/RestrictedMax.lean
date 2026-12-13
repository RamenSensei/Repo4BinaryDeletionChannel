import BDC.Claims

namespace BDC.Claims
open BDC.Cylinders BDC.Source BDC.Rate Set Filter
noncomputable section

/-- Fair independent bits, as a genuine stationary cylinder law. -/
def fairLaw : Family := fun w => ⟨(1/2 : ℝ)^w.length, by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem fair_stationary : Stationary fairLaw := by
  refine ⟨by simp [mass,fairLaw], ?_, ?_⟩ <;> intro w <;>
    simp [mass,fairLaw,pow_succ] <;> ring

theorem fair_rank_one : MinorsVanish 1 fairLaw := by
  apply (rankOne_iff_product fairLaw fair_stationary.1).mpr
  intro u v
  simp [mass,fairLaw,pow_add]

theorem rankOptimum_attained {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) {s : ℕ} (hs : 1 ≤ s) :
    ∃ P : Family, Stationary P ∧ (hankelMatrix P).cRank ≤ s ∧
      rankOptimum d s = rate d P ∧
      ∀ Q : Family, Stationary Q → (hankelMatrix Q).cRank ≤ s → rate d Q ≤ rate d P := by
  let S := {P : Family | Stationary P ∧ MinorsVanish s P}
  have fairS : fairLaw ∈ S := ⟨fair_stationary,(minorsVanish_iff_hankelRank_le s _).mpr
    (((minorsVanish_iff_hankelRank_le 1 _).mp fair_rank_one).trans (by exact_mod_cast hs))⟩
  have usc : UpperSemicontinuousOn (rate d) S := (rate_usc hd hd1).mono fun _ h => h.1
  obtain ⟨P,hP,hmax⟩ := usc.exists_isMaxOn ⟨_,fairS⟩ (bounded_stationary_compact s)
  have bound (Q : Family) (hq : Stationary Q) (hr : (hankelMatrix Q).cRank ≤ s) :
      rate d Q ≤ rate d P := isMaxOn_iff.mp hmax Q ⟨hq,(minorsVanish_iff_hankelRank_le s Q).mpr hr⟩
  have hr := (minorsVanish_iff_hankelRank_le s P).mp hP.2
  refine ⟨P,hP.1,hr,?_,bound⟩
  exact IsGreatest.csSup_eq ⟨⟨P,hP.1,hr,rfl⟩,fun _ ⟨Q,hq,hrq,e⟩ => e ▸ bound Q hq hrq⟩

theorem commonGap_of_product (exclusion : ProductNonattainment) : CommonProductGap := by
  intro d hd h1 g c C hc hC
  let S := {P : Family | Stationary P ∧ ProductBounds P g c C}
  have atWord (w : Word) : Continuous (fun P => mass P w) := continuous_subtype_val.comp (continuous_apply w)
  have atJoint (j : ℕ) (u v : Word) : Continuous (fun P => joint P j u v) :=
    continuous_finsetSum _ fun z _ => atWord (u++List.ofFn z++v)
  have boundsClosed : IsClosed {P : Family | ProductBounds P g c C} := by
    simp only [ProductBounds, ofPred_forall, ofPred_and]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun u => isClosed_iInter fun v =>
      (isClosed_le ((continuous_const.mul (atWord u)).mul (atWord v)) (atJoint j u v)).inter
        (isClosed_le (atJoint j u v) ((continuous_const.mul (atWord u)).mul (atWord v)))
  have compact : IsCompact S := (stationary_closed.inter boundsClosed).isCompact
  by_cases ne : S.Nonempty
  · have usc : UpperSemicontinuousOn (rate d) S := (rate_usc hd.le h1.le).mono fun _ h => h.1
    obtain ⟨p,hp,hm⟩ := usc.exists_isMaxOn ne compact
    have e := exclusion d hd h1 p hp.1 ⟨g,c,C,hc,hC,hp.2⟩
    exact ⟨_,sub_pos.mpr e, fun P hP hb => by simpa using isMaxOn_iff.mp hm P ⟨hP,hb⟩⟩
  · exact ⟨1,zero_lt_one,fun P hP hb => False.elim (ne ⟨P,hP,hb⟩)⟩

end
end BDC.Claims
