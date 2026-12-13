import BDC.RunObservationEntropy
import BDC.IntervalEntropy

/-! For any deterministic segmentation of a fixed raw word, the ordinary
output together with its internal cumulative cut positions recovers all
separate output words. The conditional entropy uses the actual joint law. -/
namespace BDC.SegmentedRows
open BDC.Cylinders BDC.Information BDC.Subadditivity BDC.RowSplit BDC.RunObservationEntropy
open Finset
open scoped Classical BigOperators
noncomputable section

def size : List Word → ℕ
  | [] => 0
  | x::xs => x.length+size xs

def fixed : (xs : List Word) → Raw (size xs)
  | [] => Fin.elim0
  | x::xs => Fin.append x.get (fixed xs)

theorem fixed_word (xs : List Word) : List.ofFn (fixed xs)=xs.flatten := by
  induction xs with
  | nil => simp [fixed,size]
  | cons x xs ih =>
    change List.ofFn (Fin.append x.get (fixed xs))=x++xs.flatten
    rw [List.ofFn_fin_append,List.ofFn_get,ih]

def Traces : List Word → Type
  | [] => Unit
  | x::xs => Out x.length × Traces xs

noncomputable instance tracesFintype (xs : List Word) : Fintype (Traces xs) := by
  induction xs with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons x xs ih => exact inferInstanceAs (Fintype (Out x.length × Traces xs))

def unmarked : (xs : List Word) → Traces xs → Out (size xs)
  | [], _ => ()
  | x::xs, z => join x.length (size xs) (z.1,unmarked xs z.2)

def boundaries : (xs : List Word) → Traces xs → List ℕ
  | [], _ => []
  | [_], _ => []
  | x::y::xs, z =>
    let k := (word x.length z.1).length
    k :: (boundaries (y::xs) z.2).map (k+·)

theorem number_of_cuts (xs : List Word) (z : Traces xs) : (boundaries xs z).length=xs.length-1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => rw [boundaries,List.length_cons,List.length_map,ih];simp

private theorem recover (xs : List Word) : Function.Injective (fun z : Traces xs => (unmarked xs z,boundaries xs z)) := by
  induction xs with
  | nil => intro a b _;exact Subsingleton.elim (α:=Unit) a b
  | cons x xs ih =>
    rintro ⟨a,t⟩ ⟨b,v⟩ eq
    have output := congrArg Prod.fst eq
    have cuts := congrArg Prod.snd eq
    cases xs with
    | nil =>
      have same : word x.length a = word x.length b := by
        have h := (data_join a (unmarked [] t) _).mp output
        have k := (data_join b (unmarked [] v) _).mp rfl
        simpa [size,word] using h.trans k.symm
      exact Prod.ext (by simpa only [encode_word] using congrArg (encode x.length) same) (Subsingleton.elim (α:=Unit) t v)
    | cons y ys =>
      change (word x.length a).length :: _ = (word x.length b).length :: _ at cuts
      have ⟨len,tail⟩ := List.cons.inj cuts
      have obs := split_injective x.length (size (y::ys)) (a₁:=(a,unmarked (y::ys) t)) (a₂:=(b,unmarked (y::ys) v)) (Prod.ext output len)
      have ab := congrArg Prod.fst obs
      have ends := congrArg Prod.snd obs
      change ((boundaries (y::ys) t).map ((word x.length a).length+·))=((boundaries (y::ys) v).map ((word x.length b).length+·)) at tail
      rw [len] at tail
      have tv := List.map_injective_iff.mpr (fun _ _ h=>Nat.add_left_cancel h) tail
      exact Prod.ext ab (ih (Prod.ext ends tv))

def law (d r : ℝ) : (xs : List Word) → Traces xs → ℝ
  | [], _ => 1
  | x::xs,z => Krow d r x.get z.1 * law d r xs z.2

private theorem total_mass {d r : ℝ} (one : d+r=1) (xs : List Word) : ∑ z,law d r xs z=1 := by
  induction xs with
  | nil => change (∑ _ : Unit,(1:ℝ))=1;simp
  | cons x xs ih =>
    change (∑ z : Out x.length × Traces xs, Krow d r x.get z.1*law d r xs z.2)=1
    rw [Fintype.sum_prod_type];simp only [←Finset.mul_sum,ih,mul_one,Krow_total one]

private theorem separate {d r : ℝ} (one : d+r=1) (xs : List Word) :
    entropy (law d r xs)=(xs.map fun x=>rowEntropy d r x.get).sum := by
  induction xs with
  | nil => change (∑ _ : Unit,Real.negMulLog 1)/Real.log 2 = 0;simp
  | cons x xs ih =>
    change entropy (fun z : Out x.length × Traces xs=>Krow d r x.get z.1*law d r xs z.2)=_
    rw [entropy_product _ _ (Krow_total one _) (total_mass one _),ih];rfl

private theorem expectation (d r : ℝ) (xs : List Word) (F : Out (size xs)→ℝ) :
    ∑ t, law d r xs t*F (unmarked xs t)=∑ y,Krow d r (fixed xs) y*F y := by
  induction xs with
  | nil =>
    change Unit → ℝ at F
    change (∑ _ : Unit,(1:ℝ)*F ())=∑ y : Unit,(1:ℝ)*F y
    simp
  | cons x xs ih =>
    change Out (x.length+size xs) → ℝ at F
    change (∑ z : Out x.length × Traces xs,(Krow d r x.get z.1 * law d r xs z.2)*F (join _ _ (z.1,unmarked xs z.2))) =
      ∑ y,Krow d r (Fin.append x.get (fixed xs)) y*F y
    rw [push_row,EntropyMaps.weighted]
    simp only [Fintype.sum_prod_type,mul_assoc,←Finset.mul_sum]
    congr 1;funext u;rw [ih (fun t=>F (join _ _ (u,t)))]

theorem unmarked_law (d r : ℝ) (xs : List Word) :
    push (unmarked xs) (law d r xs)=Krow d r (fixed xs) := by
  funext y
  have E := expectation d r xs (fun z=>if z=y then 1 else 0)
  simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,push] using E

def joint (d r : ℝ) (xs : List Word) :=
  obsH (law d r xs) (fun z=>(unmarked xs z,boundaries xs z))

/-- The expected negative logarithm of the actual conditional probability
of the cumulative cut vector, given the unmarked concatenation. -/
def hidden (d r : ℝ) (xs : List Word) : ℝ :=
  let q:=law d r xs
  let y:=unmarked xs
  let yc:=fun z=>(y z,boundaries xs z)
  (∑ z,q z*(Real.log (fiber q y z)-Real.log (fiber q yc z)))/Real.log 2

theorem segmented_row_entropy {d r : ℝ} (one : d+r=1) (xs : List Word) :
    (xs.map (fun x=>rowEntropy d r x.get)).sum=joint d r xs ∧
      joint d r xs=rowEntropy d r (fixed xs)+hidden d r xs := by
  have exactWord : obsH (law d r xs) (unmarked xs)=rowEntropy d r (fixed xs) := by
    rw [agrees_finite,unmarked_law];rfl
  refine ⟨(separate one xs).symm.trans (injective _ _ (recover xs)).symm,?_⟩
  rw [←exactWord]
  unfold joint hidden obsH
  simp only [mul_sub,Finset.sum_sub_distrib]
  ring

/-- Original raw coordinates of all internal boundaries, including repeated
coordinates when a piece is empty. -/
def rawCuts (start : ℕ) : List Word → List ℕ
  | [] | [_] => []
  | x::y::xs => (start+x.length)::rawCuts (start+x.length) (y::xs)

open BDC.IntervalEntropy BDC.RawGrid

private theorem pieces_le {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (xs : List Word) (pref : Word) :
    (xs.map (H d (1-d))).sum ≤ H d (1-d) xs.flatten +
      ((rawCuts pref.length xs).map (cutCost d (pref++xs.flatten))).sum := by
  induction xs generalizing pref with
  | nil => simp [rawCuts,H,rowScore,Channel.row,Channel.expect]
  | cons x xs ih =>
    cases xs with
    | nil => simp [rawCuts]
    | cons y ys =>
      let v := (y::ys).flatten
      have tail := ih (pref++x)
      change ((y::ys).map _).sum ≤ H d (1-d) v + ((rawCuts (pref++x).length (y::ys)).map (cutCost d ((pref++x)++v))).sum at tail
      have loc := cut_in_context hd hd1 pref x v []
      rw [List.append_nil,cut_eq x v] at loc
      simp only [List.length_append,List.append_assoc] at tail loc
      change H d (1-d) x + ((y::ys).map _).sum ≤ H d (1-d) (x++v) +
        (cutCost d (pref++(x++v)) (pref.length+x.length) + ((rawCuts (pref.length+x.length) (y::ys)).map (cutCost d (pref++(x++v)))).sum)
      linarith

/-- Each upper-bound term is the posterior entropy for the original full
word at the corresponding deterministic raw cut. -/
theorem hidden_le_original_cuts {d : ℝ} (hd : 0≤d) (hd1 : d≤1) (xs : List Word) :
    hidden d (1-d) xs ≤ ((rawCuts 0 xs).map (cutCost d xs.flatten)).sum := by
  obtain ⟨parts,chain⟩ := segmented_row_entropy (d:=d) (r:=1-d) (by ring) xs
  have bound := pieces_le hd hd1 xs []
  have part (x : Word) : rowEntropy d (1-d) x.get=H d (1-d) x := by rw [←H_ofFn,List.ofFn_get]
  simp only [List.length_nil,List.nil_append] at bound
  simp only [part] at parts
  rw [←H_ofFn,fixed_word] at chain
  linarith

end
end BDC.SegmentedRows
