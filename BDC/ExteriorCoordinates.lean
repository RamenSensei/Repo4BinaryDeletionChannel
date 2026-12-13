import BDC.Exterior

/-! Identification of the observation sigma-algebras with the usual coordinate
sigma-algebras on the integer lattice. -/
namespace BDC.Exterior
open BDC.TwoSided MeasureTheory Set
noncomputable section

private theorem read_coordinates (a : ℕ → ℤ) :
    observed (fun x : Path => fun j => x (a j))=cylinderEvents (X:=fun _ : ℤ=>Bool) (range a) := by
  let f (x : Path) (j : ℕ) := x (a j)
  apply le_antisymm
  · letI : MeasurableSpace Path := cylinderEvents (X:=fun _ : ℤ=>Bool) (range a)
    apply Measurable.comap_le
    apply measurable_pi_lambda; intro j
    exact measurable_cylinderEvent_apply (X:=fun _ : ℤ=>Bool) (Δ:=range a) (Set.mem_range_self j)
  · unfold cylinderEvents;apply iSup_le;intro i;apply iSup_le
    rintro ⟨j,rfl⟩
    have read : @Measurable _ _ (observed f) _ f := measurable_iff_comap_le.mpr le_rfl
    exact ((measurable_pi_apply j).comp read).comap_le

theorem past_coordinates (s : ℤ) : observed (past s) = cylinderEvents (X:=fun _ : ℤ=>Bool) (Iio s) := by
  change observed (fun x : Path => fun j : ℕ => x (s-1-j)) = _
  rw [read_coordinates (fun j : ℕ => s-1-j)]
  congr 1;ext k;constructor
  · rintro ⟨j,rfl⟩;change s-1-(j:ℤ)<s;omega
  · intro h;change k<s at h;exact ⟨(s-1-k).toNat,by dsimp;omega⟩

theorem future_coordinates (s : ℤ) : observed (ray s) = cylinderEvents (X:=fun _ : ℤ=>Bool) (Ici s) := by
  change observed (fun x : Path => fun j : ℕ => x (s+j)) = _
  rw [read_coordinates (fun j : ℕ => s+j)]
  congr 1;ext k;constructor
  · rintro ⟨j,rfl⟩;change s≤s+(j:ℤ);omega
  · intro h;change s ≤ k at h;exact ⟨(k-s).toNat,by dsimp;omega⟩

theorem outside_coordinates (s t : ℤ) : observed (outside s t) = cylinderEvents (X:=fun _ : ℤ=>Bool) (Iio s ∪ Ici t) := by
  apply le_antisymm
  · letI : MeasurableSpace Path := cylinderEvents (X:=fun _ : ℤ=>Bool) (Iio s ∪ Ici t)
    apply Measurable.comap_le
    apply measurable_pi_lambda;intro j
    apply Measurable.prodMk
    · exact measurable_cylinderEvent_apply (Or.inl (show s-1-(j:ℤ)<s by omega))
    · exact measurable_cylinderEvent_apply (Or.inr (show t≤t+(j:ℤ) by omega))
  · unfold cylinderEvents;apply iSup_le;intro i;apply iSup_le
    intro hi
    have read : @Measurable _ _ (observed (outside s t)) _ (outside s t) := measurable_iff_comap_le.mpr le_rfl
    rcases hi with lo|up
    · have h : s-1-((s-1-i).toNat:ℤ)=i := by change i<s at lo;omega
      have m := ((measurable_pi_apply (s-1-i).toNat).comp read).fst.comap_le
      change MeasurableSpace.comap (fun x : Path => x (s-1-((s-1-i).toNat:ℤ))) _ ≤ _ at m
      rwa [h] at m
    · have h : t+((i-t).toNat:ℤ)=i := by change t ≤ i at up;omega
      have m := ((measurable_pi_apply (i-t).toNat).comp read).snd.comap_le
      change MeasurableSpace.comap (fun x : Path => x (t+((i-t).toNat:ℤ))) _ ≤ _ at m
      rwa [h] at m

end
end BDC.Exterior
