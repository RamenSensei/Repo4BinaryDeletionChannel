import BDC.BlockSource

namespace BDC.BlockSource
open BDC.Channel BDC.Information BDC.Rate BDC.Subadditivity BDC.Source
open BDC.Cylinders (Family mass)
noncomputable section

/-- Exhausting the pending suffix consumes a deterministic prefix, then starts
at the next independent block boundary. -/
theorem match_suffix {n : ℕ} (p : InputLaw (n+1)) (l u v : Word) (hl : l.length≤n) (hu : u.length=l.length) :
    prob p (encode n l) (u++v) = if l=u then prob p (encode n []) v else 0 := by
  induction l generalizing u with
  | nil => have eq := List.length_eq_zero_iff.mp hu; simp [eq]
  | cons a l ih =>
    cases u with
    | nil => simp at hu
    | cons b u =>
      have lu : u.length=l.length := by simpa using hu
      change next p b (fun s => prob p s (u++v)) (encode n (a::l)) = _
      rw [next,word_encode _ _ hl]
      dsimp only
      rw [ih u (by simp at hl; omega) lu]
      by_cases h : a=b <;> simp [h]

theorem block_prefix {n : ℕ} (p : InputLaw (n+1)) (x : Raw (n+1)) (v : Word) :
    mass (source p) (List.ofFn x++v)=p.val x*mass (source p) v := by
  classical
  rw [List.ofFn_succ]
  let tail (z : Raw (n+1)) := List.ofFn fun i => z i.succ
  change next p (x 0) (fun s => prob p s (tail x++v)) (encode n []) = _
  rw [next,word_encode _ _ (by simp)]
  change (∑ z : Raw (n+1), if z 0=x 0 then p.val z*prob p (encode n (tail z)) (tail x++v) else 0) = _
  have matchEq (z : Raw (n+1)) := match_suffix p (tail z) (tail x) v (by simp [tail]) (by simp [tail])
  simp only [matchEq]
  rw [Finset.sum_eq_single x]
  · simp [source,mass]
  · intro j _ hj
    by_cases h0 : j 0=x 0
    · have htail : tail j≠tail x := by
        intro he; apply hj; apply List.ofFn_injective
        simp only [List.ofFn_succ,h0,show List.ofFn (fun i => j i.succ)=tail j from rfl,he]; rfl
      simp [h0,htail]
    · simp [h0]
  · simp

def marginalLaw {n : ℕ} (p : InputLaw (n+1)) (m : ℕ) : InputLaw m :=
  ⟨marginal (source p) m,marginal_nonneg _ _,by
    simpa only [marginal,List.nil_append,(consistent p).1] using BDC.Sliding.suffix_total _ (consistent p) m []⟩

theorem marginal_product {n : ℕ} (p : InputLaw (n+1)) (m : ℕ) :
    marginalLaw p ((n+1)+m) = BDC.IndependentBlocks.product p (marginalLaw p m) := by
  let e := Fin.appendEquiv (n+1) m (α:=Bool)
  apply Subtype.ext; funext x
  obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective x
  change mass (source p) (List.ofFn (e (u,v))) = p.val (e.symm (e (u,v))).1 * _ 
  rw [Equiv.symm_apply_apply]
  change mass (source p) (List.ofFn (Fin.append u v)) = p.val u * mass (source p) (List.ofFn v)
  rw [List.ofFn_fin_append,block_prefix]

theorem repeated_info {d : ℝ} (hd : 0≤d) (hd1 : d≤1) {n : ℕ} (p : InputLaw (n+1)) (k : ℕ) :
    k*(mutualInfoBits d (1-d) p.val-BDC.IndependentBlocks.cost d (1-d) (n+1)) ≤
      blockInfo d (source p) (k*(n+1)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    exact BDC.Sliding.info_nonneg hd hd1 _ (consistent p) 0
  | succ k ih =>
    have H := BDC.IndependentBlocks.product_lower d (1-d) hd (sub_nonneg.mpr hd1) (by ring)
      p (marginalLaw p (k*(n+1)))
    rw [← marginal_product] at H
    rw [Nat.succ_mul,Nat.add_comm (k*(n+1)) (n+1)]
    change _ ≤ mutualInfoBits d (1-d) (marginalLaw p ((n+1)+k*(n+1))).val
    change _ ≤ mutualInfoBits d (1-d) (marginalLaw p (k*(n+1))).val at ih
    push_cast; linarith

end
end BDC.BlockSource
