import BDC.PhaseRelative

/-! TIT §VII.B. The finite-dimensional space of phase prediction rows turns
uniform mixing into exponential relative mixing, with constants uniform over
all supported or unsupported aligned words. -/
namespace BDC.PhaseExponential
open BDC.InvariantRank BDC.PathLaw BDC.PathJoint BDC.Cylinders BDC.AlignedLaw BDC.PhaseRelative
open BDC.PhaseCycle BDC.TailPartition BDC.PhaseMixing MeasureTheory ProbabilityTheory Set Submodule
open scoped BigOperators
noncomputable section

private def ahead {p : ℕ} (j : ℕ) : (Words p → ℝ) →ₗ[ℝ] (Words p → ℝ) where
  toFun f v := ∑ z : Fin (p*j) → Bool, f (cat (gap p j z) v)
  map_add' f g := by funext v; simp [Finset.sum_add_distrib]
  map_smul' c f := by funext v; simp [Finset.mul_sum]

private theorem ahead_row (ν : Measure Path) {p : ℕ} (j : ℕ) (u v : Words p) :
    ahead j (H ν u) v=separated ν j u v := by
  simp [ahead,separated,H,cat,weight,List.append_assoc]

private theorem again (ν : Measure Path) {p : ℕ} (j k : ℕ) (u v : Words p) :
    ahead k (separated ν j u) v=separated ν (j+k) u v := by
  change _ = ∑ z : Fin (p*(j+k)) → Bool, ν.real (BDC.InvariantRank.wordAtom ((u.val++List.ofFn z)++v.val))
  rw [Nat.mul_add,← (Fin.appendEquiv (p*j) (p*k)).sum_comp _,Fintype.sum_prod_type,Finset.sum_comm]
  simp [ahead,separated,H,weight,cat,gap,Fin.appendEquiv,List.ofFn_fin_append,List.append_assoc]

private theorem unit (ν : Measure Path) [IsProbabilityMeasure ν] {p : ℕ} (j : ℕ) (u : Words p) :
    separated ν j u (empty p) = weight ν u := by
  rw [separated_eq];simp [empty,weight,BDC.InvariantRank.wordAtom]

private theorem fixed (ν : Measure Path) [IsProbabilityMeasure ν] {p : ℕ}
    (st : MeasurePreserving shift^[p] ν ν) (j : ℕ) (v : Words p) :
    ahead j (weight ν) v=weight ν v := by
  have eq := separated_eq ν j (empty p) v
  have inv := (st.iterate j).measureReal_preimage (measurable_wordAtom v.val).nullMeasurableSet
  rw [←Function.iterate_mul] at inv
  change separated ν j (empty p) v=_
  rw [eq];simpa [empty,weight,BDC.InvariantRank.wordAtom] using inv

private def advance (ν : Measure Path) {p : ℕ} (j : ℕ) : (Words p → ℝ) →ₗ[ℝ] (Words p → ℝ) :=
  ahead j - (LinearMap.proj (empty p)).smulRight (weight ν)

private theorem adv (ν : Measure Path) {p : ℕ} (j) (f : Words p → ℝ) (v) :
    advance ν j f v=ahead j f v-f (empty p)*weight ν v := rfl

private theorem adv_row (ν : Measure Path) {p : ℕ} (j : ℕ) (u : Words p) :
    advance ν j (H ν u) = defect ν j u := by
  funext v;rw [adv,ahead_row];simp [defect,H,cat,empty,weight]

private theorem adv_defect (ν : Measure Path) [IsProbabilityMeasure ν] {p : ℕ}
    (st : MeasurePreserving shift^[p] ν ν) (j k : ℕ) (u : Words p) :
    advance ν k (defect ν j u) = defect ν (j+k) u := by
  have eq : defect ν j u = separated ν j u - (weight ν u) • weight ν := rfl
  funext v;rw [adv,eq,map_sub,map_smul]
  have one : weight ν (empty p) = 1 := by simp [weight,empty,wordAtom]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,again,fixed ν st,unit,one,mul_one,
    sub_self,zero_mul,sub_zero,defect]

private def Bound (ν : Measure Path) {p : ℕ} (j : ℕ) (e : ℝ) : Prop :=
  ∀ u v : Words p, |defect ν j u v| ≤ e*weight ν u*weight ν v

private theorem fee (ν : Measure Path) {p : ℕ} (f : Words p → ℝ)
    (hf : f∈span ℝ (range (H ν))) :
    ∃ B : ℝ, 0≤B ∧ ∀ j e, 0≤e → Bound ν (p:=p) j e → ∀ v, |advance ν j f v|≤B*e*weight ν v := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u,rfl⟩:=h
    exact ⟨weight ν u,measureReal_nonneg,fun j e _ h v => by
      rw [adv_row,mul_comm (weight ν u)];exact h u v⟩
  | zero => exact ⟨0,le_rfl,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨A,hA,h⟩:=ha;obtain ⟨B,hB,k⟩:=hb
    exact ⟨A+B,add_nonneg hA hB,fun j e he hj v => by
      simp only [map_add,Pi.add_apply,add_mul];exact (abs_add_le ..).trans (add_le_add (h j e he hj v) (k j e he hj v))⟩
  | smul a f _ hf =>
    obtain ⟨B,hB,H⟩:=hf
    exact ⟨|a| * B,mul_nonneg (abs_nonneg _) hB,fun j e he hj v => by
      simpa only [map_smul,Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc] using
        mul_le_mul_of_nonneg_left (H j e he hj v) (abs_nonneg a)⟩

private theorem memory (ν : Measure Path) [IsProbabilityMeasure ν] {p : ℕ}
    (st : MeasurePreserving shift^[p] ν ν) (fin : FiniteDimensional ℝ (span ℝ (range (H ν (p:=p))))) :
    ∃ C : ℝ, 1≤C ∧ ∀ j k a b, 0≤a → 0≤b → Bound ν (p:=p) j a → Bound ν (p:=p) k b →
      Bound ν (p:=p) (j+k) (C*a*b) := by
  let R := span ℝ (range (H ν (p:=p)))
  let I := { x : (Words p→ℝ) × ℝ // x.1∈R ∧ ∀ v, |x.1 v|≤x.2 }
  let F (i : I) := i.val.1
  have lim : FiniteDimensional ℝ (span ℝ (range F)) :=
    FiniteDimensional.of_injective (Submodule.inclusion (show span ℝ (range F) ≤ R from
      span_le.mpr (by rintro _ ⟨i,rfl⟩;exact i.2.1))) (Submodule.inclusion_injective _)
  obtain ⟨m,r,coord,B,bn,bound,rep⟩ := WindowCoords.coordinates F (fun i=>i.val.2)
    (fun i v=>i.2.2 v) lim
  choose D dn costs using fun l : Fin m => fee ν _ (r l).2.1
  let C := max 1 (∑ l, B l*D l)
  refine ⟨C,le_max_left ..,fun j k a b ha hb hja hkb u v => ?_⟩
  have zmem : defect ν j u ∈ R := by
    have eq : defect ν j u = (∑ z : Fin (p*j) → Bool, H ν (cat u (gap p j z))) - weight ν u • H ν (empty p) := by
      funext v; simp [defect,separated,Finset.sum_apply,H,cat,empty,weight]
    rw [eq]
    exact R.sub_mem (R.sum_mem fun z _=>subset_span ⟨_,rfl⟩) (R.smul_mem _ (subset_span ⟨_,rfl⟩))
  let t : I := ⟨(defect ν j u,a*weight ν u),zmem,fun v => (hja u v).trans
    (mul_le_of_le_one_right (mul_nonneg ha measureReal_nonneg) (measureReal_le_one))⟩
  have eq : defect ν j u = ∑ l, coord t l • F (r l) := by
    funext v;simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using rep t v
  rw [←adv_defect ν st j k u,eq,map_sum,Finset.sum_apply]
  calc
    _ ≤ ∑ l, |coord t l| * |advance ν k (F (r l)) v| := by
      simpa only [map_smul,Pi.smul_apply,smul_eq_mul,abs_mul] using
        Finset.abs_sum_le_sum_abs (fun l : Fin m => advance ν k (coord t l • F (r l)) v) Finset.univ
    _ ≤ ∑ l, (B l*(a*weight ν u))*(D l*b*weight ν v) := Finset.sum_le_sum fun l _ =>
      mul_le_mul (bound t l) (costs l k b hb hkb v) (abs_nonneg _) ((abs_nonneg _).trans (bound t l))
    _ = (∑ l, B l*D l)*(a*b*weight ν u*weight ν v) := by
      rw [Finset.sum_mul];apply Finset.sum_congr rfl;intros;ring
    _ ≤ C*(a*b*weight ν u*weight ν v) := mul_le_mul_of_nonneg_right (le_max_right ..)
      (by exact mul_nonneg (mul_nonneg (mul_nonneg ha hb) measureReal_nonneg) measureReal_nonneg)
    _ = _ := by ring

private theorem plain_bound (ν : Measure Path) [IsProbabilityMeasure ν] {p : ℕ}
    (st : MeasurePreserving shift^[p] ν ν) (fin : FiniteDimensional ℝ (span ℝ (range (H ν (p:=p))))) :
    ∃ B : ℝ, 0<B ∧ ∀ j, Bound ν (p:=p) j B := by
  obtain ⟨m,r,w,B,bn,hb,rep⟩:=WindowCoords.coordinates (H ν (p:=p)) (weight ν)
    (fun u v => (marginal_bound ν p st u v).1) fin
  let C := ∑ l,B l
  have cn : 0≤C := Finset.sum_nonneg fun l _ => bn l
  have pair (u v : Words p) : H ν u v ≤ C*weight ν u*weight ν v := by
    calc
      _ = ∑ l,H ν (r l) v*w u l := rep u v
      _ ≤ ∑ l, weight ν v*(B l*weight ν u) := Finset.sum_le_sum fun l _ =>
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul (marginal_bound ν p st _ _).2 (hb u l) (abs_nonneg _) measureReal_nonneg)
      _ = _ := by simp [C,Finset.sum_mul,Finset.mul_sum,mul_comm,mul_assoc]
  refine ⟨C+1,by linarith,fun j u v => ?_⟩
  have left : ∑ z : Fin (p*j) → Bool, weight ν (cat u (gap p j z)) = weight ν u := by
    simpa [separated,H,cat,empty,weight] using unit ν j u
  have right : separated ν j u v ≤ C*weight ν u*weight ν v := by
    calc
      _ ≤ ∑ z : Fin (p*j) → Bool, C*weight ν (cat u (gap p j z))*weight ν v :=
        Finset.sum_le_sum fun z _=> pair _ _
      _ = _ := by rw [←Finset.sum_mul,←Finset.mul_sum,left]
  have nn : 0≤separated ν j u v := Finset.sum_nonneg fun _ _=>measureReal_nonneg
  have un : 0≤weight ν u*weight ν v := mul_nonneg measureReal_nonneg measureReal_nonneg
  rw [defect,abs_le];constructor <;> nlinarith [mul_nonneg cn un]

/-- Exponential relative mixing on the block alphabet. The same prefactor and
base work for every gap and every pair of words, including zero-mass words. -/
theorem geometric (ν : Measure Path) [IsProbabilityMeasure ν] {p : ℕ}
    (st : MeasurePreserving shift^[p] ν ν) (fin : FiniteDimensional ℝ (span ℝ (range (H ν (p:=p)))))
    (mix : Psi ν p) : ∃ K ρ : ℝ, 0<K ∧ 0<ρ ∧ ρ<1 ∧ ∀ j (u v : Words p),
      |separated ν j u v-weight ν u*weight ν v| ≤ K*ρ^j*weight ν u*weight ν v := by
  obtain ⟨C,C1,step⟩:=memory ν st fin
  have cp : 0<C := zero_lt_one.trans_le C1
  let e := (2*C)⁻¹
  have ep : 0<e := inv_pos.mpr (by positivity)
  obtain ⟨g,hg⟩ := mix e ep
  let b := g+1
  have bp : 0<(b:ℝ) := by dsimp [b];positivity
  let ρ := Real.exp (-Real.log 2/(b:ℝ))
  have pos : 0<ρ := Real.exp_pos _
  have lt1 : ρ<1 := by exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos (by norm_num))) bp)
  have halved : ρ^b=(2:ℝ)⁻¹ := by
    rw [show ρ^b=Real.exp ((b:ℝ)*(-Real.log 2/b)) from (Real.exp_nat_mul ..).symm]
    rw [show (b:ℝ)*(-Real.log 2/b) = -Real.log 2 by field_simp,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have cut : Bound ν (p:=p) b e := hg b (Nat.le_succ g)
  obtain ⟨M,mp,all⟩:=plain_bound ν st fin
  let K := 2*M
  have kp : 0<K := by dsimp [K];positivity
  refine ⟨K,ρ,kp,pos,lt1,?_⟩
  change ∀ j, Bound ν (p:=p) j (K*ρ^j)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j<b
    · have power : (2:ℝ)⁻¹≤ρ^j := halved ▸ pow_le_pow_of_le_one pos.le lt1.le small.le
      have Kpow : M≤K*ρ^j := by dsimp only [K];nlinarith [mul_le_mul_of_nonneg_left power mp.le]
      intro u v
      exact (all j u v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Kpow measureReal_nonneg) measureReal_nonneg)
    · have jb : b≤j := le_of_not_gt small
      have low : j-b<j := Nat.sub_lt (by omega) (by dsimp [b];omega)
      have recur :=  step (j-b) b (K*ρ^(j-b)) e (mul_nonneg kp.le (pow_nonneg pos.le _)) ep.le (ih _ low) cut
      rw [Nat.sub_add_cancel jb] at recur
      have scale : C*(K*ρ^(j-b))*e = K*ρ^j := by
        conv_rhs => rw [←Nat.sub_add_cancel jb,pow_add,halved]
        dsimp only [e];field_simp
      rwa [scale] at recur

/-- Each actual positive tail phase of a finite-rank stationary binary process
has a uniform exponential relative comparison across its block-aligned gaps. -/
theorem phase {P : Family} (hp : Stationary P) (s : ℕ) (hs : MinorsVanish s P)
    (μ : Measure Path) [IsProbabilityMeasure μ] (hm : ∀ n, Matches P n μ)
    {F : Finset (Set Path)} (atoms : Atoms μ F) (i : F) (p : ℕ) (hpos : 0<p)
    (per : shift^[p] ⁻¹' i.val =ᵐ[μ] i.val) :
    ∃ K ρ : ℝ, 0<K ∧ 0<ρ ∧ ρ<1 ∧ ∀ j (u v : Words p),
      |separated (cond μ i.val) j u v-weight (cond μ i.val) u*weight (cond μ i.val) v| ≤
        K*ρ^j*weight (cond μ i.val) u*weight (cond μ i.val) v := by
  let : IsProbabilityMeasure (cond μ i.val) := cond_isProbabilityMeasure (atoms.piece _ i.2).positive
  have pres := measurePreserving_shift P hp μ hm
  have hE := TailRank.tail_measurable (atoms.piece _ i.2).tail
  exact geometric _ (conditional_preserving pres hE p per) (finite_rows P s hs μ hm pres i.val hE p per)
    (phase_psi P s hs μ hm pres atoms i p hpos per)

end
end BDC.PhaseExponential
