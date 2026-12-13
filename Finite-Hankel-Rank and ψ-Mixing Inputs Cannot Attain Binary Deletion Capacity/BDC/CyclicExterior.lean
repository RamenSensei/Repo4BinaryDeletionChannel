import BDC.ExteriorGeneral
import BDC.PhaseFull
import BDC.CyclicPath

namespace BDC.CyclicExterior
open BDC.Cylinders BDC.Information BDC.Source BDC.CyclicGeometry BDC.TwoSided BDC.ExteriorAtoms BDC.Exterior MeasureTheory Set
noncomputable section

theorem joint_lower {P : Family} (S : System P) (i : Fin S.h) (u v : Word) (g : Nat)
    (hg : S.h+S.G≤g) :
    S.c*BDC.Cylinders.mass (S.phases i) u*BDC.Cylinders.mass (S.phases (S.advance i (u.length+g))) v ≤ joint (S.phases i) g u v := by
  open BDC.Thinning in
  obtain ⟨k,hk,align,bd⟩ := S.boundary_aligned i u
  let j := g-k
  have up : k+j=g := by dsimp [j];omega
  have index : S.advance i j = S.advance i (u.length+g) := by
    obtain ⟨m,hm⟩ := align
    have eq : i.val+(u.length+g) = (i.val+j)+S.h*m := by omega
    apply Fin.ext; simp only [System.advance,eq,Nat.add_mul_mod_self_left]
  have en :
      ENNReal.ofReal S.c * S.F i u * S.F (S.advance i (u.length+g)) v ≤ BDC.Thinning.skip g (fun w => S.F i (u++w)) v := by
    have comp := BDC.Thinning.exactSum_mono j (fun z => (bd (z++v)).1)
    change _ ≤ BDC.Thinning.skip j (BDC.Thinning.skip k (fun w => S.F i (u++w))) v at comp
    rw [BDC.Thinning.skip_comp,up,BDC.Thinning.exactSum_smul] at comp
    change (ENNReal.ofReal S.c * S.F i u) * BDC.Thinning.skip j (S.F i) v ≤ _ at comp
    rwa [S.skip_phase,index] at comp
  have e : ENNReal.ofReal (S.c*BDC.Cylinders.mass (S.phases i) u*BDC.Cylinders.mass (S.phases (S.advance i (u.length+g))) v) ≤ ENNReal.ofReal (joint (S.phases i) g u v) := by
    simpa only [BDC.Thinning.raw_gap_eq,BDC.Thinning.skip,System.F,BDC.Thinning.raw,List.append_assoc,
      ENNReal.ofReal_mul S.lower_pos.le, ENNReal.ofReal_mul (mul_nonneg S.lower_pos.le (S.nn i u))] using en
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg (fun z _ => S.nn i _))).mp e


/-- Positions in the two-sided path may start at arbitrary phases. The
given index law advances by each raw offset and requires no one-step
stationarity of the phase path measure. -/
theorem event_bounds {P : Family} (S : System P) (μ : Measure Path) [IsProbabilityMeasure μ]
    (index : ℤ → Fin S.h) (next : ∀ s n, index (s+(n:ℕ)) = S.advance (index s) n)
    (mat : ∀ s n (a : Raw n), μ.real (TwoSided.atom s a)=marginal (S.phases (index s)) n a) :
    EventBounds μ (S.h+S.G) S.c S.C := by
  apply event_of_atoms
  intro s j hj u v
  have one (t : ℤ) (w : Word) : μ.real (word t w) = mass (S.phases (index t)) w := by
    simpa only [←word_ofFn,List.ofFn_get,marginal] using mat t w.length w.get
  dsimp only
  have step : index (s+u.length+j)=S.advance (index s) (u.length+j) := by
    simpa only [Nat.cast_add,←add_assoc] using next s (u.length+j)
  rw [pair_local μ _ s (mat s) j u v,one,one,step]
  exact ⟨joint_lower S _ u v j hj,PhaseFull.joint_upper S _ u v j hj⟩

/-- TIT Lemma 1 on every cyclic phase. The actual probability measure lives
on all integer sites. Both full exteriors are jointly observable; the core
probability on the right-hand side is taken in its own starting phase. -/
theorem full_conditional {P : Family} (S : System P) (i : Fin S.h) :
    ∃ μ : ProbabilityMeasure Path,
      (∀ s n (a : Raw n), (μ:Measure Path).real (TwoSided.atom s a)=
        marginal (S.phases (CyclicPath.phaseAt S i s)) n a) ∧
      EventBounds μ (S.h+S.G) S.c S.C ∧
      ∀ (s : ℤ) (j k : ℕ), S.h+S.G ≤ j → S.h+S.G ≤ k → ∀ w : Word,
        let ρ := (μ:Measure Path)
        let m := observed (outside s (s+j+w.length+k))
        let p := mass (S.phases (CyclicPath.phaseAt S i (s+j))) w
        let W := (word (s+j) w).indicator (fun _ => (1:ℝ))
        ∀ᵐ x ∂ρ, S.c^2/S.C*p ≤ ρ[W | m] x ∧
          ρ[W | m] x ≤ S.C^2/S.c*p := by
  obtain ⟨μ,mat⟩ := CyclicPath.exists_law S i
  have cmp := event_bounds S μ (CyclicPath.phaseAt S i) (CyclicPath.phaseAt_add_nat S i) mat
  refine ⟨μ,mat,cmp,?_⟩
  intro s j k hj hk w
  have e : (μ:Measure Path).real (word (s+j) w) = mass (S.phases (CyclicPath.phaseAt S i (s+j))) w := by
    simpa only [←word_ofFn,List.ofFn_get,marginal] using mat (s+j) w.length w.get
  simpa only [e] using core_conditional_of_bounds μ S.lower_pos S.upper_pos cmp hj hk s w

end
end BDC.CyclicExterior
