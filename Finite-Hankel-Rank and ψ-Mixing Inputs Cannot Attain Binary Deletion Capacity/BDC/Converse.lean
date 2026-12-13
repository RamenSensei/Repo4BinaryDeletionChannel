import BDC.Operational
import BDC.Decoding

namespace BDC.Operational
open BDC.Channel BDC.Information BDC.Rate BDC.Subadditivity BDC.Decoding Finset Filter
open scoped Classical Topology
noncomputable section

/-- Average-error form of the converse for a decoder on the unmarked output word. -/
theorem finite_converse {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) {n M : ℕ} (hm : 0<M)
    (enc : Fin M → Raw n) (dec : Word → Fin M) :
    (1-avgError d enc dec)*bits M ≤ blockCapacity d n + 1 := by
  letI : Nonempty (Fin M) := ⟨⟨0,hm⟩⟩
  let D := fun y : Out n => dec (word n y)
  let score := fun x : Fin M => ∑ y : Out n, if D y=x then Krow d (1-d) (enc x) y else 0
  let err := fun x : Fin M=> expect d (1-d) (List.ofFn (enc x)) (fun y=>if dec y=x then 0 else 1)
  have both (x) : score x+err x=1 := by
    let j := fun y : Word => if dec y=x then (1:ℝ) else 0
    have e : score x = ∑ y : Out n, row d (1-d) (List.ofFn (enc x)) (word n y)*j (word n y) := by
      apply sum_congr rfl;intro y _
      change (if D y=x then _ else 0) = _*(if D y=x then 1 else 0)
      split_ifs <;> simp [Krow]
    rw [e,sum_out n (fun y=>row d (1-d) (List.ofFn (enc x)) y*j y)]
    have a := sum_row_mul d (1-d) (List.ofFn (enc x)) j
    rw [List.length_ofFn] at a
    rw [a];dsimp only [err];rw [←expect_add]
    convert expect_const d (1-d) (by ring) (List.ofFn (enc x)) 1 using 2
    funext y;by_cases eq : dec y=x <;> simp [j,eq]
  have hm' : (M:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have avg : ∑ x, uniform (Fin M) x*score x = 1-avgError d enc dec := by
    simp only [uniform,Fintype.card_fin,←mul_sum]
    change _ = 1 - (∑ x, err x)/M
    have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => both x)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    field_simp
    linarith
  have b : (∑ x, uniform (Fin M) x*score x)*Real.log (Fintype.card (Fin M)) - Real.log 2 ≤ blockCapacity d n*Real.log 2 := by
    convert code_lower d hd hd1 enc D using 1
    congr 2
    apply sum_congr rfl;intro x _;congr 1
    apply sum_congr rfl;intro y _;by_cases e : D y=x <;> simp [e]
  rw [avg,Fintype.card_fin] at b
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  rw [bits,←mul_div_assoc,div_le_iff₀ h2]
  linarith

theorem achievable_le {d R : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (h : Achievable d R) :
    R ≤ capacity d := by
  have bounded (ε : ℝ) (he : 0<ε) (he' : ε≤1) : (1-ε)*(R-ε)≤capacity d := by
    have lt := (optimum_rate_tends_capacity hd hd1).add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at lt
    apply ge_of_tendsto lt
    filter_upwards [h ε he,eventually_gt_atTop 0] with n a hn
    obtain ⟨M,hm,enc,dec,err,rr⟩ := a
    have n0 : (0:ℝ)<n := by exact_mod_cast hn
    have bn : 0≤bits M/n := div_nonneg
      (div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Real.log_nonneg (by norm_num))) n0.le
    have f := finite_converse hd hd1 hm enc dec
    calc
      _ ≤ (1-ε)*(bits M/n) := mul_le_mul_of_nonneg_left rr (by linarith)
      _ ≤ (1-avgError d enc dec)*(bits M/n) := mul_le_mul_of_nonneg_right (by linarith) bn
      _ ≤ _ := by rw [←mul_div_assoc,←add_div]; exact div_le_div_of_nonneg_right f n0.le
  let eps := fun k : ℕ => 1 / ((k+1:ℕ):ℝ)
  have et : Tendsto eps atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have lo := (tendsto_const_nhds (x:= (1:ℝ))).sub et
  have hi := (tendsto_const_nhds (x:=R)).sub et
  have sol := le_of_tendsto' (lo.mul hi) fun k=> bounded (eps k) (by dsimp [eps];positivity)
    (by dsimp [eps];apply (div_le_one (by positivity)).mpr;exact_mod_cast Nat.succ_pos k)
  simpa using sol

theorem achievable_zero (d : ℝ) : Achievable d 0 := by
  intro ε he
  filter_upwards with n
  let enc := fun (_:Fin 1) (_:Fin n)=>false
  let dec := fun (_:Word)=>(0:Fin 1)
  refine ⟨1,by decide,enc,dec,?_,?_⟩
  · have eq (j : Fin 1) : (fun y=> if dec y=j then (0:ℝ) else 1) = fun _=>0 := by
      funext y;simp [Subsingleton.elim (dec y) j]
    simpa [avgError,eq,expect_zero] using he.le
  · simp [bits];linarith

theorem operational_le {d : ℝ} (hd : 0≤d) (hd1 : d≤1) : operationalCapacity d≤capacity d :=
  csSup_le ⟨0,achievable_zero d⟩ (fun _ h=>achievable_le hd hd1 h)

theorem operational_eq_of_achievable {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (a : Achievable d (capacity d)) :
    operationalCapacity d=capacity d :=
  le_antisymm (operational_le hd hd1) (le_csSup ⟨capacity d,fun _ h=>achievable_le hd hd1 h⟩ a)

end
end BDC.Operational
