import BDC.FalseProbe
import BDC.ReverseTrace

namespace BDC.Probe
open BDC.Thinning BDC.Source BDC.Channel BDC.Information BDC.FiniteMixing
open BDC.Cylinders (Stationary Family mass)
noncomputable section

private def flip {n : ℕ} (x : Raw n) : Raw n := fun i => x i.rev

private theorem flip_word {n : ℕ} (x : Raw n) : List.ofFn (flip x) = (List.ofFn x).reverse := by
  apply List.ext_getElem <;> simp [flip,Fin.rev,List.getElem_reverse]
  intro i hi; congr 1; apply Fin.ext; dsimp; omega

theorem sum_flip (n : ℕ) (f : Word → ℝ) :
    (∑ x : Raw n, f (List.ofFn x).reverse) = ∑ x : Raw n, f (List.ofFn x) := by
  let e : Equiv.Perm (Raw n) := ⟨flip,flip,by intro x;funext i;simp [flip],by intro x;funext i;simp [flip]⟩
  simpa only [e,Equiv.coe_fn_mk,flip_word] using Equiv.sum_comp e (fun x => f (List.ofFn x))

theorem reverse_bounds (P : Family) {g : ℕ} {c C : ℝ} (h : ProductBounds P g c C) :
    ProductBounds (reversed P) g c C := by
  intro j hj u v
  have eq : joint (reversed P) j u v = joint P j v.reverse u.reverse := by
    unfold joint
    simp only [mass,reversed,List.reverse_append,← List.append_assoc]
    exact sum_flip j (fun z => mass P (v.reverse++z++u.reverse))
  rw [eq]
  have bd := h j hj v.reverse u.reverse
  change c*mass P u.reverse*mass P v.reverse ≤ _ ∧ _ ≤ C*mass P u.reverse*mass P v.reverse
  simpa only [mul_right_comm _ (mass P v.reverse) (mass P u.reverse)] using bd

theorem expect_reverse (d r : ℝ) (x : Word) (f : Word → ℝ) :
    expect d r x.reverse (fun z=>f z.reverse) = expect d r x f := by
  induction x generalizing f with
  | nil => rfl
  | cons a x ih =>
    rw [List.reverse_cons,expect_append]
    simp only [Channel.expect,List.append_nil,List.reverse_append,List.reverse_singleton,List.singleton_append]
    have rule (c : ℝ) (h : Word → ℝ) : expect d r x.reverse (fun z => c*h z.reverse) = c*expect d r x h := by
      conv_lhs => arg 4; intro z; rw [mul_comm]
      rw [expect_mul_right,ih,mul_comm]
    rw [expect_add,rule d f,rule r (fun z=>f (a::z))]

theorem row_reverse (d r : ℝ) (u v : Word) : row d r u.reverse v.reverse = row d r u v := by
  unfold row
  rw [← expect_reverse d r u (fun z=> if z=v then 1 else 0)]
  congr 1; funext z
  have e : z=v.reverse ↔ z.reverse=v := by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp [e]

def leftFalseAt (d : ℝ) (Q : Word → ℝ) (u z : Word) (o k m : ℕ) (α : ℝ) : ℝ :=
  @ite ℝ (o+k ≤ z.length ∧ Passes d (1-d) α Q m u (((z.reverse.drop o).take k).reverse))
    (Classical.propDecidable _) 1 0

/-- Left-boundary candidate read in chronological order, even though its offset
is counted backwards from the raw probe. The right of the interval is truncated. -/
theorem fixed_left_false {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (P : Family) (hP : Stationary P) (g : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (bounds : ProductBounds P g c C) (letters : ∀ b : Bool, 0 < mass P [b]) :
    ∃ B : ℝ, 0 < B ∧ ∀ u n o k m α,
      (∑ x : Raw n, mass P (List.ofFn x++u) *
        expect d (1-d) (List.ofFn x) (fun z => leftFalseAt d (retained d P) u z o k m α)) ≤
        B*mass P u*Real.exp (-(m:ℝ)*α) := by
  classical
  let R := reversed P
  have l (b : Bool) : 0 < mass R [b] := by simpa [R,mass,reversed] using letters b
  obtain ⟨B,hB,h⟩ := fixed_false_test hd0 hd1 R (stationary_reverse P hP) g hc hC (reverse_bounds P bounds) l
  refine ⟨B,hB,fun u n o k m α=> ?_⟩
  let L := fun z => leftFalseAt d (retained d P) u z o k m α
  have e (z : Word) : falseAt d (retained d R) u.reverse z o k m α = L z.reverse := by
    unfold falseAt L leftFalseAt
    simp only [List.reverse_reverse,List.length_reverse]
    let v := (z.drop o).take k
    have q : retained d R v = retained d P v.reverse := by simpa [R] using retained_reverse hd0.le hd1 P hP v.reverse
    have row : Channel.row d (1-d) u.reverse v = Channel.row d (1-d) u v.reverse := by
      simpa using row_reverse d (1-d) u v.reverse
    simp only [Passes,← show v = (z.drop o).take k from rfl,q,row]
  have ex (x : Word) : expect d (1-d) x (fun z => falseAt d (retained d R) u.reverse z o k m α) =
      expect d (1-d) x.reverse L := by
    simp only [e]
    simpa using expect_reverse d (1-d) x.reverse L
  have mEq (x : Word) : mass R (u.reverse++x) = mass P (x.reverse++u) := by simp [R,mass,reversed]
  have b := h u.reverse n o k m α
  rw [falseMass_eq] at b
  simp only [ex,mEq] at b
  rw [← sum_flip n (fun x => mass P (x++u)*expect d (1-d) x L)]
  simpa [R,mass,reversed] using b

end
end BDC.Probe
