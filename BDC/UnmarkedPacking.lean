import BDC.Typical

/-! Finite random coding for truly unmarked deletion outputs. A receiver
checks every vector of candidate survivor lengths. The unparsed suffix
accommodates arbitrary raw padding. -/
namespace BDC.UnmarkedPacking
open BDC.Channel BDC.Information BDC.Rate BDC.Subadditivity BDC.Packing
open scoped BigOperators
noncomputable section

def joined {m k : ℕ} (y : Fin k → Out m) : Word :=
  (List.ofFn (fun i => word m (y i))).flatten

def data {m k : ℕ} (x : Fin k → Raw m) : Word :=
  (List.ofFn (fun i => List.ofFn (x i))).flatten

private theorem data_length {m k : ℕ} (x : Fin k → Raw m) : (data x).length=k*m := by
  induction k with
  | zero => simp [data]
  | succ k ih =>
    simp only [data,List.ofFn_succ,List.flatten_cons,List.length_append,List.length_ofFn]
    rw [show (List.ofFn (fun i : Fin k => List.ofFn (x i.succ))).flatten.length=k*m from ih _]
    rw [Nat.add_mul,one_mul,Nat.add_comm]

def send {m k : ℕ} (tail : ℕ) (x : Fin k → Raw m) : Raw (k*m+tail) :=
  let w := data x ++ List.replicate tail false
  fun i => w[i.val]'(by simpa only [w,List.length_append,data_length,List.length_replicate] using i.isLt)

private theorem send_word {m k : ℕ} (tail : ℕ) (x : Fin k → Raw m) :
    List.ofFn (send tail x)=data x ++ List.replicate tail false := by
  apply List.ext_getElem
  · simp [data_length]
  · intros; simp only [List.getElem_ofFn,send]

theorem row_dot {n : ℕ} (d r : ℝ) (x : Raw n) (F : Word → ℝ) :
    ∑ y : Out n, Krow d r x y * F (word n y) = expect d r (List.ofFn x) F := by
  change (∑ y : Out n, (fun w => row d r (List.ofFn x) w * F w) (word n y)) = _
  rw [sum_out n (fun w => row d r (List.ofFn x) w * F w)]
  simpa only [List.length_ofFn] using sum_row_mul d r (List.ofFn x) F

private theorem blocks_dot {m k : ℕ} (d r : ℝ) (x : Fin k → Raw m) (tail : Word) (F : Word → ℝ) :
    expect d r (data x++tail) F = ∑ y : Fin k → Out m,
      (∏ i,Krow d r (x i) (y i)) * expect d r tail (fun t => F (joined y++t)) := by
  induction k generalizing F with
  | zero => simp [data,joined]
  | succ k ih =>
    change expect d r ((List.ofFn (fun i => List.ofFn (x i))).flatten++tail) F = _
    rw [List.ofFn_succ,List.flatten_cons,List.append_assoc,expect_append]
    rw [←row_dot]
    simp_rw [show (List.ofFn (fun i : Fin k => List.ofFn (x i.succ))).flatten=data (fun i => x i.succ) from rfl,ih]
    let eq := Fin.consEquiv (fun _ : Fin (k+1) => Out m)
    rw [←eq.sum_comp (fun y => (∏ i,Krow d r (x i) (y i)) * expect d r tail (fun t => F (joined y++t))),Fintype.sum_prod_type]
    simp only [eq,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,joined,List.ofFn_succ,
      List.flatten_cons,List.append_assoc,Finset.mul_sum,mul_assoc]

def split {m : ℕ} : (k : ℕ) → (Fin k → Fin (m+1)) → Word → Fin k → Out m
  | 0, _, _ => Fin.elim0
  | k+1, c, y => Fin.cons (encode m (y.take (c 0).val))
      (split k (fun j => c j.succ) (y.drop (c 0).val))

def lengths {m k : ℕ} (y : Fin k → Out m) (i : Fin k) : Fin (m+1) :=
  ⟨(word m (y i)).length,Nat.lt_succ_of_le (word_len ..)⟩

theorem real_split {m k : ℕ} (y : Fin k → Out m) (t : Word) : split k (lengths y) (joined y++t) = y := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    funext j
    refine Fin.cases ?_ (fun u => ?_) j
    · simp [split,joined,List.ofFn_succ,lengths,List.append_assoc,encode_word]
    · have h := congrFun (ih (fun u => y u.succ)) u
      simp only [split,Fin.cons_succ,lengths,joined,List.ofFn_succ,List.flatten_cons,List.append_assoc,List.drop_left]
      exact h

def test {m k : ℕ} (d : ℝ) (p : InputLaw m) (η : ℝ) (x : Fin k → Raw m) (y : Word) : Prop :=
  ∃ c : Fin k → Fin (m+1), Typical.threshold d p η k ≤ Typical.like d p x (split k c y)

private theorem avg_like {m k : ℕ} (d : ℝ) (p : InputLaw m) (y : Fin k → Out m) :
    ∑ x : Fin k → Raw m, (∏ i,p.val (x i)) * Typical.like d p x y ≤ 1 := by
  simp only [Typical.like,←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun i a => p.val a*(Krow d (1-d) a (y i)/outputMass d (1-d) p.val (word m (y i))))]
  have one (i : Fin k) : ∑ a, p.val a*(Krow d (1-d) a (y i)/outputMass d (1-d) p.val (word m (y i))) =
      if outputMass d (1-d) p.val (word m (y i))=0 then 0 else 1 := by
    simp only [div_eq_mul_inv,←mul_assoc,←Finset.sum_mul]
    change (outputMass d (1-d) p.val (word m (y i)))*(outputMass d (1-d) p.val (word m (y i)))⁻¹=_
    by_cases h : outputMass d (1-d) p.val (word m (y i))=0
    · simp [h]
    · simpa only [h,ite_false] using mul_inv_cancel₀ h
  simp only [one]
  exact Finset.prod_le_one (fun _ _ => by split <;> norm_num) (fun _ _ => by split <;> norm_num)

private theorem sum_flags {I : Type*} [Fintype I] (p : I → Prop) :
    flag (∃ i,p i) ≤ ∑ i,flag (p i) := by
  classical
  by_cases h : ∃ i,p i
  · obtain ⟨i,hi⟩ := h
    have hh := Finset.single_le_sum (s:=Finset.univ) (fun i _ => flag_pos (p i)) (Finset.mem_univ i)
    simpa [flag,hi,show ∃ i,p i from ⟨i,hi⟩] using hh
  · simp [flag,h]

private theorem false_mass {m k : ℕ} {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (p : InputLaw m) (η : ℝ) (y : Word) :
    (∑ x : Fin k → Raw m,(∏ i,p.val (x i))*flag (test d p η x y))
    ≤ (m+1:ℝ)^k / Typical.threshold d p η k := by
  let T := Typical.threshold d p η k
  let q (x : Fin k → Raw m) := ∏ i,p.val (x i)
  have nn (x : Fin k → Raw m) : 0≤q x := Finset.prod_nonneg (fun _ _ => p.property.1 _)
  have tp : 0<T := Real.exp_pos _
  have one (c : Fin k → Fin (m+1)) :
      ∑ x,q x * flag (T ≤ Typical.like d p x (split k c y)) ≤ 1/T := by
    apply (le_div_iff₀ tp).mpr
    rw [Finset.sum_mul]
    apply le_trans _ (avg_like d p (split k c y))
    apply Finset.sum_le_sum
    intro x _
    rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (nn x)
    by_cases h : T≤Typical.like d p x (split k c y)
    · simpa [flag,h] using h
    · simp only [flag,h,ite_false,zero_mul]
      apply Finset.prod_nonneg; intro i _
      apply div_nonneg (row_nonneg d (1-d) hd (sub_nonneg.mpr hd1) _ _)
      exact Finset.sum_nonneg (fun x _ => mul_nonneg (p.property.1 _) (row_nonneg d (1-d) hd (sub_nonneg.mpr hd1) _ _))
  calc
    _ ≤ ∑ x, q x * ∑ c, flag (T ≤ Typical.like d p x (split k c y)) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_flags _) (nn x)
    _ = ∑ c, ∑ x,q x * flag (T ≤ Typical.like d p x (split k c y)) := by simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ _ : Fin k → Fin (m+1), (1/T) := Finset.sum_le_sum (fun c _ => one c)
    _ = _ := by simp [T,div_eq_mul_inv]

theorem finite {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (m : ℕ) (p : InputLaw m) (η : ℝ) (k tail M : ℕ) (pos : 0<M) :
    ∃ enc : Fin M → Raw (k*m+tail), ∃ dec : Word → Fin M, Operational.avgError d enc dec ≤
      Typical.miss d p η k + (M:ℝ)*(m+1:ℝ)^k/Typical.threshold d p η k := by
  let n := k*m+tail
  let T := Typical.threshold d p η k
  let q (x : Fin k → Raw m) := ∏ i,p.val (x i)
  let W (x : Fin k → Raw m) := Krow d (1-d) (send tail x)
  let pass (x : Fin k → Raw m) (o : Out n) := test d p η x (word n o)
  have nn (x : Fin k → Raw m) : 0≤q x := Finset.prod_nonneg (fun _ _ => p.property.1 _)
  have qt : ∑ x,q x=1 := by
    dsimp [q]; rw [←Fintype.prod_sum (fun _ : Fin k => p.val)]
    simp only [p.property.2,Finset.prod_const_one]
  have wn (x) (y : Out n) : 0 ≤ W x y := row_nonneg d (1-d) hd (sub_nonneg.mpr hd1) _ _
  have wt (x) : ∑y,W x y=1 := Krow_total (by ring) _
  have bad (x : Fin k → Raw m) :
      ∑ y,W x y*flag (¬pass x y) ≤ ∑ z : Fin k → Out m,(∏ i,Krow d (1-d) (x i) (z i))*
        flag (¬(T≤Typical.like d p x z)) := by
    change (∑ o, Krow d (1-d) (send tail x) o * (fun w => flag (¬test d p η x w)) (word n o)) ≤ _
    rw [row_dot d (1-d) (send tail x) (fun w => flag (¬test d p η x w)),send_word,blocks_dot]
    apply Finset.sum_le_sum
    intro z _
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun i _ => row_nonneg d (1-d) hd (sub_nonneg.mpr hd1) _ _))
    rw [←expect_const d (1-d) (by ring) (List.replicate tail false) (flag (¬(T≤Typical.like d p x z)))]
    apply expect_mono d (1-d) hd (sub_nonneg.mpr hd1)
    intro endw
    by_cases h : T≤Typical.like d p x z
    · have he : test d p η x (joined z++endw) := ⟨lengths z,by rwa [real_split]⟩
      simp [flag,h,he]
    · simp only [flag,h,not_false_eq_true,ite_true]; split <;> norm_num
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => mul_le_mul_of_nonneg_left (bad x) (nn x))
  obtain ⟨a,dec,small⟩ := one_shot q W pass nn qt wn wt (fun o => false_mass hd hd1 p η (word n o)) M pos
  let enc (j : Fin M) := send tail (a j)
  let read (w : Word) := dec (encode n w)
  refine ⟨enc,read,?_⟩
  have integral (j : Fin M) : expect d (1-d) (List.ofFn (enc j)) (fun w => if read w=j then 0 else 1) =
      ∑ o,W (a j) o * flag (dec o≠j) := by
    rw [←row_dot]
    apply Finset.sum_congr rfl
    intro o _
    change _ * (if dec (encode n (word n o))=j then 0 else 1) = _
    rw [encode_word]
    by_cases hj : dec o=j <;> simp [flag,hj,W,enc]
  unfold Operational.avgError
  rw [Finset.sum_congr rfl (fun j _ => integral j)]
  apply small.trans
  rw [mul_div_assoc]
  apply add_le_add_left
  simpa only [Typical.miss,q,T] using hb

end
end BDC.UnmarkedPacking
