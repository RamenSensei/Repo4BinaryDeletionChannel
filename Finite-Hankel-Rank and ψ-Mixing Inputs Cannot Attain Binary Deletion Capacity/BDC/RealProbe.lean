import BDC.Concentration
import BDC.ProbeMean

namespace BDC.Probe
open BDC.Source BDC.Rate BDC.Information BDC.Channel BDC.Chunk Finset
open BDC.Cylinders (Stationary Family)
noncomputable section

def pieces (A : ℕ) : ℕ → Word → List Word
  | 0,_ => []
  | n+1,w => w.take A :: pieces A n (w.drop A)

theorem pieces_spec (A n : ℕ) (w : Word) (hw : w.length = n*A) :
    (pieces A n w).flatten = w ∧ (pieces A n w).length = n ∧
    ∀ x ∈ pieces A n w, x.length = A := by
  induction n generalizing w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
    simp [this,pieces]
  | succ n ih =>
    rw [Nat.succ_mul] at hw
    have := ih (w.drop A) (by simp [hw])
    simp only [pieces,List.flatten_cons,List.length_cons,List.mem_cons] at *
    refine ⟨by rw [this.1,List.take_append_drop],by omega,?_⟩
    rintro x (rfl | hx)
    · simp [hw]
    · exact this.2.2 x hx

theorem piece_score (A n : ℕ) (f : Word → ℝ) (w : Word) :
    total A f n w = ((pieces A n w).map f).sum := by
  induction n generalizing w <;> simp_all [pieces,total]

/-- Reliability of the actual unmarked full-probe likelihood threshold, averaged over
the stationary raw law and its independent deletion masks. Both tails decay exponentially. -/
theorem real_probe {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (P : Family) (hP : Stationary P)
    {g : ℕ} {c C : ℝ} (bounds : ProductBounds P g c C) (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C)
    (hR : 0 < rate d P) (Q : Word → ℝ) (hQ : ∀ y, 0 < Q y) (h0 : Q [] = 1)
    (hcons : ∀ u, Q (u++[false])+Q (u++[true])=Q u)
    (K : ℝ) (hK : 0 < K) (hp : ∀ y z, Q (y++z) ≤ K*Q y*Q z) :
    ∃ (A : ℕ) (B ρ : ℝ), 0 < A ∧ 0 < B ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ m,
      (∑ x : Raw (m*A), marginal P (m*A) x *
        expect d (1-d) (List.ofFn x) (fun y =>
          @ite ℝ (Passes d (1-d) 1 Q m (List.ofFn x) y) (Classical.propDecidable _) 0 1)) ≤ B*ρ^m := by
  classical
  let F := predictor d (1-d) Q
  obtain ⟨A,hA,hmean⟩ := large_probe_mean hd.le hd1.le P hP hR Q hQ h0 hcons (Real.log K+3)
  let μ := ∑ x : Raw A, marginal P A x * F (List.ofFn x)
  change Real.log K + 3 < μ at hmean
  let f := fun w : Word => if w.length = A then F w - μ else 0
  let M := 1+∑ x : Raw A, |F (List.ofFn x)-μ|
  have M0 : 0 < M := by dsimp [M]; positivity
  have bnd (w : Word) (_ : w.length ≤ A) : |f w| ≤ M := by
    by_cases hw : w.length = A
    · let u : Raw A := fun i => w.get (i.cast hw.symm)
      have eq : List.ofFn u = w := by apply List.ext_getElem <;> simp [u,hw]
      have h := single_le_sum (s:=univ) (f:=fun x : Raw A => |F (List.ofFn x)-μ|)
        (fun i _ => abs_nonneg _) (mem_univ u)
      rw [eq] at h; simp only [f,hw,if_true]; dsimp [M];linarith
    · simpa only [f,hw,if_false,abs_zero] using M0.le
  have cent : ∑ x : Raw A, marginal P A x*f (List.ofFn x) = 0 := by
    simp only [f,List.length_ofFn,if_true,mul_sub,sum_sub_distrib,← sum_mul,marginal_total P hP,one_mul,μ,sub_self]
  obtain ⟨B,b,Bpos,bpos,ht⟩ := lower_tail P hP bounds hc hc1 hC A g (by nlinarith) f M M0 bnd cent 1 zero_lt_one
  obtain ⟨ρ,r0,r1,hm⟩ := genuine_probe_reliability hd (sub_pos.mpr hd1) (by ring) Q hQ h0 K hK hp A
    (a:=1) zero_lt_one
  let q := max ρ (Real.exp (-b))
  have qpos : 0 < q := (Real.exp_pos _).trans_le (le_max_right ..)
  refine ⟨A,B+1,q,hA,by linarith,qpos,max_lt r1 (Real.exp_lt_one_iff.mpr (by linarith)),fun m => ?_⟩
  let p := marginal P (m*A)
  let err := fun w => expect d (1-d) w (fun y => @ite ℝ (Passes d (1-d) 1 Q m w y) (Classical.propDecidable _) 0 1)
  have bd (x : Raw (m*A)) : p x*err (List.ofFn x) ≤
      (if total A f m (List.ofFn x) ≤ -(m:ℝ)*1 then p x else 0) + p x*ρ^m := by
    let w := List.ofFn x
    let xs := pieces A m w
    have spec := pieces_spec A m w (by simp [w])
    have pp : 0 ≤ p x := marginal_nonneg P _ x
    have re : 0 ≤ ρ^m := pow_nonneg r0 _
    split_ifs with h
    · have h' : err w ≤ 1 := by
        calc
          _ ≤ expect d (1-d) w (fun _ => 1) := by
            apply Channel.expect_mono d (1-d) hd.le (sub_nonneg.mpr hd1.le); intro y;split <;> norm_num
          _ = 1 := expect_const _ _ (by ring) _ _
      exact (mul_le_mul_of_nonneg_left h' pp).trans (by rw [mul_one];linarith [mul_nonneg pp re])
    · have fs : (xs.map f).sum = (xs.map F).sum - m*μ := by
        have sub (l : List Word) (hl : ∀ v ∈ l, v.length = A) :
            (l.map f).sum = (l.map F).sum - l.length*μ := by
          induction l with
          | nil => simp
          | cons v l ih =>
            simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
            rw [ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))]
            simp only [f,hl v List.mem_cons_self,if_true]
            ring
        exact (sub xs spec.2.2).trans (by rw [spec.2.1])
      rw [piece_score] at h
      change ¬ (xs.map f).sum ≤ _ at h; rw [fs] at h
      have lo : (xs.length:ℝ)*(Real.log K + 1 + 1) ≤ (xs.map F).sum := by
        rw [spec.2.1]; nlinarith [mul_le_mul_of_nonneg_left hmean.le (Nat.cast_nonneg m)]
      have e := hm 1 xs (fun x hx => (spec.2.2 _ hx).le) lo
      change expect d (1-d) xs.flatten _ ≤ ρ^xs.length at e
      rw [spec.1,spec.2.1] at e
      simpa only [zero_add] using mul_le_mul_of_nonneg_left e pp
  calc
    _ ≤ _ := sum_le_sum (fun x _ => bd x)
    _ ≤ B*Real.exp (-b*m)+ρ^m := by
      rw [sum_add_distrib,← sum_mul,show ∑ x, p x = 1 from marginal_total P hP _,one_mul]
      exact add_le_add_left (ht m) _
    _ ≤ _ := by
      have exp_eq : Real.exp (-b*m) = (Real.exp (-b))^m := by
        rw [← Real.exp_nat_mul,mul_comm]
      rw [exp_eq,add_mul,one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right ρ _) m) Bpos.le)
        (pow_le_pow_left₀ r0 (le_max_left ρ (Real.exp (-b))) m)

end
end BDC.Probe
