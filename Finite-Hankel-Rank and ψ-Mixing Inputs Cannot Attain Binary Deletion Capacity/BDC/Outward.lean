import BDC.Window

namespace BDC.Thinning
open BDC.Cylinders BDC.Source BDC.Information
open scoped ENNReal
noncomputable section

/-- Indicator that the finite, unmarked output starts with the requested word. -/
def start : Word → Word → E
  | [],_ => 1
  | _::_,[] => 0
  | a::y,b::z => if a=b then start y z else 0

def prefixWindow (d : E) (n : ℕ) (F : Word → E) (y : Word) : E :=
  exactSum n (fun x => F x * Channel.expect d (1-d) x (start y))

private theorem start_null (d : E) (hd : d ≤ 1) (x : Word) :
    Channel.expect d (1-d) x (start []) = 1 :=
  Channel.expect_const _ _ (add_tsub_cancel_of_le hd) _ _

private theorem start_cons (d : E) (a b : Bool) (x y : Word) :
    Channel.expect d (1-d) (b::x) (start (a::y)) =
      d*Channel.expect d (1-d) x (start (a::y)) +
      (if b=a then (1-d)*Channel.expect d (1-d) x (start y) else 0) := by
  cases a <;> cases b <;> simp [Channel.expect,start,Channel.expect_zero]

theorem prefixWindow_le_read (d : E) (hd : d ≤ 1) (n : ℕ) (F : Word → E)
    (hF : ∀ w, F (w++[false])+F (w++[true])=F w) (y : Word) :
    prefixWindow d n F y ≤ read d y F := by
  induction n generalizing F y with
  | zero =>
    cases y with
    | nil => simp [prefixWindow,exactSum,Channel.expect,start,read]
    | cons a y => simp [prefixWindow,exactSum,Channel.expect,start]
  | succ n ih =>
    have child (b : Bool) (w : Word) : F (b::(w++[false])) + F (b::(w++[true])) = F (b::w) := hF (b::w)
    cases y with
    | nil =>
      simp only [prefixWindow,start_null d hd,mul_one,read]
      simpa using (exactSum_right (n+1) F hF []).le
    | cons a y =>
      rw [read_head]
      have e : prefixWindow d (n+1) F (a::y) =
          (1-d)*prefixWindow d n (fun t => F (a::t)) y + d*prefixWindow d n (skip 1 F) (a::y) := by
        cases a <;>
          simp only [prefixWindow, exactSum, start_cons, skip_one, Bool.false_eq_true, Bool.true_eq_false,
            ↓reduceIte, add_zero, mul_add, add_mul, mul_left_comm (F _), exactSum_add, exactSum_smul] <;> ac_rfl
      rw [e]
      exact add_le_add (mul_le_mul_right (ih _ (child a) y) _) (mul_le_mul_right (ih _ (skip_consistent F hF) _) _)

/-- The finite right exterior must actually contain offset+length retained sites.
Each summand denotes the requested word beginning after one exact offset prefix. -/
def offsetWindow (d : E) (n o : ℕ) (F : Word → E) (y : Word) : E :=
  exactSum o fun u => prefixWindow d n F (u++y)

theorem exact_at_offset (o : ℕ) (y z : Word) :
    exactSum o (fun u => start (u++y) z) = if o ≤ z.length then start y (z.drop o) else 0 := by
  have zeroSum (n : ℕ) : exactSum n (fun _ => 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [exactSum,ih,add_zero]
  induction o generalizing z with
  | zero => simp [exactSum]
  | succ o ih =>
    cases z with
    | nil =>
      simp [exactSum,start,zeroSum]
    | cons a z =>
      cases a <;> simp [exactSum,start,ih,zeroSum]

theorem finite_offset_domination {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (P : Family) (hP : Stationary P) (g : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (bounds : ProductBounds P g c C) (letters : ∀ b : Bool, 0 < mass P [b]) :
    ∃ B : E, B ≠ ⊤ ∧ ∀ u y n o,
      offsetWindow (ENNReal.ofReal d) n o (fun w => raw P (u++w)) y ≤
        B * raw P u * read (ENNReal.ofReal d) y (raw P) := by
  let δ := ENNReal.ofReal d
  have hd : δ < 1 := by simpa [δ] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd0.le).mpr hd1
  obtain ⟨B,fin,h⟩ := conditional_prefix_domination hd0 hd1 P hP g hc hC bounds letters
  refine ⟨B,fin,fun u y n o => ?_⟩
  let F := fun w => raw P (u++w)
  have cons (w) : F (w++[false])+F (w++[true])=F w := by simpa only [F,← List.append_assoc] using raw_right P hP (u++w)
  calc
    _ ≤ exactSum o (fun t => (B*raw P u)*read δ (t++y) (raw P)) :=
      exactSum_mono o fun t => (prefixWindow_le_read δ hd.le n F cons (t++y)).trans (h u (t++y))
    _ = _ := by
      rw [exactSum_smul]
      exact congrArg (fun x => B*raw P u*x) (exactSum_left o (fun v => read δ v (raw P)) (read_left δ hd (raw P) (raw_left P hP)) y)

end
end BDC.Thinning
