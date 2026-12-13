import BDC.RawGrid

/-! A realized buffered edit path decomposes the original and final raw
words into the very same intervening pieces and the changed padded cells. -/
namespace BDC.Patches
open BDC.Channel BDC.Information BDC.Source BDC.SupportEdit BDC.EditCost BDC.RawGrid BDC.CoupledEdit
open BDC.Cylinders (Family)
noncomputable section

/-- All recorded coordinates are absolute raw boundary positions. -/
inductive Plan (L : ℕ) (J K : Word) : ℕ → Word → Word → List ℕ → Prop
  | done (a : ℕ) (tail : Word) : Plan L J K a tail tail []
  | patch {a : ℕ} (gap p q h t : Word) {old new : Word} {rest : List ℕ}
      (hp : p.length=L) (hq : q.length=L) (hh : h.length=L) (ht : t.length=L)
      (next : Plan L J K (a+gap.length+(J.length+2*L)) old new rest) :
      Plan L J K a (gap ++ ((p++J++q)++old)) (gap ++ ((h++K++t)++new)) ((a+gap.length)::rest)

def part (a n : ℕ) (x : Word) : Word := (x.drop a).take n

private theorem combine (a n : ℕ) (x : Word) : part a n x ++ x.drop (a+n) = x.drop a := by
  simpa only [part,List.drop_drop] using List.take_append_drop n (x.drop a)

private theorem part_len {a l : ℕ} {x : Word} (h : a+l ≤ x.length) : (part a l x).length=l := by
  simp [part,Nat.min_eq_left (show l ≤ x.length-a by omega)]

private theorem get_prefix {i j : ℕ} (h : i ≤ j) {x y : Word} (he : x.take j=y.take j) : x.take i=y.take i := by
  simpa [List.take_take,Nat.min_eq_left h,Nat.min_eq_right h] using congrArg (List.take i) he

private theorem drop_prefix {i j : ℕ} (h : i ≤ j) {x y : Word} (he : x.take j=y.take j) :
    part i (j-i) x = part i (j-i) y := by
  simpa [part,List.drop_take] using congrArg (List.drop i) he

private theorem prefix_path (P : Family) (n L : ℕ) (J K : Word) (xs : List ℕ) (edge : ℕ)
    (hl : ∀ i ∈ xs, edge ≤ i) {x z : Atom P n} {moved}
    (path : Path (xs.map (fun i => cell P n i L J K)) x z moved) :
    (List.ofFn x.val).take edge = (List.ofFn z.val).take edge := by
  induction xs generalizing x z moved with
  | nil => cases path; rfl
  | cons i es ih =>
    cases path with
    | skip p => exact ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) p
    | move hx hy he p =>
      exact (get_prefix (hl i (by simp)) (congrArg Prod.fst he)).trans
        (ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) p)

private theorem split_cell {a i L : ℕ} (J : Word) (x : Word) (hi : a ≤ i)
    (core : coreAt i L J.length x=J) :
    x.drop a = part a (i-a) x ++ ((part i L x ++ J ++ part (i+L+J.length) L x) ++ x.drop (i+(J.length+2*L))) := by
  have g := combine a (i-a) x
  have l := combine i L x
  have m := combine (i+L) J.length x
  have r := combine (i+L+J.length) L x
  have eq : part (i+L) J.length x=J := by simpa only [part,coreAt,List.drop_drop] using core
  rw [eq] at m
  rw [Nat.add_sub_of_le hi] at g
  rw [←g,←l,←m,←r]
  simp only [List.append_assoc]
  congr 4 <;> first | omega | congr 1 <;> omega

/-- Geometry for any ordered, disjoint, finite sequence of actual cells.
Every surviving edit has two genuine buffer words on each row. -/
theorem plan_of_path (P : Family) (n L : ℕ) (J K : Word) (len : J.length=K.length)
    (root : Atom P n) (xs : List ℕ) (a : ℕ)
    (ord : xs.Pairwise (fun i j => i+(J.length+2*L) ≤ j))
    (fits : ∀ i ∈ xs, i+(J.length+2*L) ≤ n) (beg : ∀ i ∈ xs, a ≤ i)
    {x z : Atom P n} {moved} (path : Path (xs.map (fun i => cell P n i L J K)) x z moved) :
    Plan L J K a ((List.ofFn x.val).drop a) ((List.ofFn z.val).drop a)
      (moved.map (fun t => (t.exterior root).1.length)) := by
  induction xs generalizing a x z moved with
  | nil => cases path; exact .done _ _
  | cons i es ih =>
    obtain ⟨after,hord⟩ := List.pairwise_cons.mp ord
    have later (j) (hj : j ∈ es) := fits j (List.mem_cons_of_mem _ hj)
    have fit := fits i (by simp)
    have hi := beg i (by simp)
    cases path with
    | skip p => exact ih a hord later (fun j hj => beg j (List.mem_cons_of_mem _ hj)) p
    | @move _ _ _ y _ tail hx hy he p =>
      let w := J.length+2*L
      let xw := List.ofFn x.val
      let yw := List.ofFn y.val
      let zw := List.ofFn z.val
      let edge := i+w
      have suf : xw.drop edge=yw.drop edge := by
        have h := congrArg Prod.snd he
        change (((xw.drop i).drop L).drop J.length).drop L = (((yw.drop i).drop L).drop J.length).drop L at h
        simp only [List.drop_drop] at h
        simpa only [show edge=i+L+J.length+L by dsimp [edge,w]; omega] using h
      have pref : yw.take edge=zw.take edge := prefix_path P n L J K es edge after p
      have ext : xw.take i=yw.take i := congrArg Prod.fst he
      have gz : part a (i-a) xw = part a (i-a) zw :=
        drop_prefix hi (ext.trans (get_prefix (by dsimp [edge,w]; omega) pref))
      have oldcore : coreAt i L J.length xw=J := (Finset.mem_filter.mp hx).2
      have newcore : coreAt i L K.length zw=K := by
        have base : coreAt i L K.length yw=K := (Finset.mem_filter.mp hy).2
        have small := get_prefix (show i+L+K.length≤edge by dsimp [edge,w]; omega) pref
        have eq := drop_prefix (i := i+L) (j := i+L+K.length) (by omega) small
        simp only [Nat.add_sub_cancel_left] at eq
        simp only [coreAt,List.drop_drop] at base ⊢
        exact eq.symm.trans base
      have po := split_cell J xw hi oldcore
      have pn := split_cell K zw hi newcore
      rw [←len] at pn
      have oldlen : xw.length=n := List.length_ofFn
      have newlen : zw.length=n := List.length_ofFn
      have gaplen : (part a (i-a) xw).length=i-a := part_len (by omega)
      have next := ih edge hord later after p
      change Plan L J K edge (yw.drop edge) (zw.drop edge) _ at next
      rw [←suf] at next
      have firstlen : ((cell P n i L J K).exterior root).1.length=i := by
        simp only [cell,outside,List.length_take,List.length_ofFn]
        exact min_eq_left (by omega)
      change Plan L J K a (xw.drop a) (zw.drop a) (((cell P n i L J K).exterior root).1.length :: _)
      rw [po,pn,←gz,firstlen]
      convert Plan.patch (L:=L) (J:=J) (K:=K) (a:=a) (part a (i-a) xw) (part i L xw) (part (i+L+J.length) L xw)
        (part i L zw) (part (i+L+J.length) L zw)
        (part_len (by omega)) (part_len (by omega)) (part_len (by omega)) (part_len (by omega)) (by
          rw [gaplen,Nat.add_sub_of_le hi]
          exact next) using 1
      rw [gaplen,Nat.add_sub_of_le hi]

theorem realized (P : Family) (k L : ℕ) (J K : Word) (hlen : J.length=K.length)
    {x z : Atom P (k*(J.length+2*L))} {moved} (path : Path (cells P k L J K) x z moved) :
    Plan L J K 0 (List.ofFn x.val) (List.ofFn z.val) (moved.map (fun t => (t.exterior x).1.length)) := by
  let w := J.length+2*L
  let xs := (List.range k).map (fun i => i*w)
  have he : xs.map (fun i => cell P (k*w) i L J K) = cells P k L J K := by simp [cells,xs,w,Function.comp_def]
  have ord : xs.Pairwise (fun i j => i+w ≤ j) := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_lt_range (n:=k)).imp
    intro i j h
    simpa [Nat.add_mul] using Nat.mul_le_mul_right w h
  have fits (i : ℕ) (hi : i ∈ xs) : i+w ≤ k*w := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have ht := List.mem_range.mp hj
    simpa [Nat.add_mul] using Nat.mul_le_mul_right w ht
  rw [←he] at path
  simpa only [List.drop_zero] using plan_of_path P (k*w) L J K hlen x xs 0 ord fits (fun _ _ => Nat.zero_le _) path

end
end BDC.Patches
