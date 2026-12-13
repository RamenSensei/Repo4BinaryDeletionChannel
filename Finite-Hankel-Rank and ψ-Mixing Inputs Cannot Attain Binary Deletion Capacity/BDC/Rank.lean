import Std

/-! The fixed-gap specification argument in TIT §VI.A and ISIT §IV.
    A word is supported if its cylinder has positive probability. The hypotheses here
    are stated directly on that language. The conclusion supplies a nonempty period
    whose powers, of all lengths, belong to the language. -/
namespace BDC.Periodic

/-- Concatenate a word with itself a specified number of times. -/
def wordPower (word : List α) : Nat → List α
  | 0 => []
  | n + 1 => wordPower word n ++ word

/-- Enumerate all words of a given length over the supplied finite alphabet. -/
def wordsOfLength (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap fun a => (wordsOfLength alphabet n).map (a :: ·)

theorem mem_wordsOfLength (alphabet : List α) (full : ∀ a, a ∈ alphabet)
    (w : List α) : w ∈ wordsOfLength alphabet w.length := by
  induction w with
  | nil => simp [wordsOfLength]
  | cons a t ih => exact List.mem_flatMap.mpr ⟨a, full a, List.mem_map.mpr ⟨t, ih, rfl⟩⟩

theorem length_of_mem_wordsOfLength (alphabet : List α) (k : Nat) (w : List α)
    (hw : w ∈ wordsOfLength alphabet k) : w.length = k := by
  induction k generalizing w with
  | zero =>
    have : w = [] := by simpa [wordsOfLength] using hw
    simp [this]
  | succ k ih =>
    obtain ⟨a, _, hw'⟩ := List.mem_flatMap.mp hw
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw'
    simp [ih t ht]

private theorem nat_min_image {X : Type u} [Nonempty X] (cost : X → Nat) :
    ∃ x, ∀ y, cost x ≤ cost y := by
  classical
  have aux (n : Nat) (x : X) (hx : cost x = n) : ∃ z, ∀ y, cost z ≤ cost y := by
    induction n using Nat.strongRecOn generalizing x with
    | ind n ih =>
      by_cases existsBetter : ∃ y, cost y < n
      · obtain ⟨y, hy⟩ := existsBetter
        exact ih (cost y) hy y rfl
      · exact ⟨x, fun y => by
          have h : ¬ cost y < n := fun h => existsBetter ⟨y, h⟩
          omega⟩
  let x := Classical.choice (inferInstance : Nonempty X)
  exact aux (cost x) x rfl

private theorem filter_mono_predicate {α : Type u} (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) (xs : List α) :
    (xs.filter p).Sublist (xs.filter q) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    cases hp : p x with
    | true => simpa [List.filter_cons, hp, h x hp] using ih.cons_cons x
    | false =>
      cases hq : q x with
      | false => simpa [List.filter_cons, hp, hq] using ih
      | true => simpa [List.filter_cons, hp, hq] using ih.cons x

/-- For a factorial language over a finite alphabet, a fixed allowable gap for every
    pair of nonempty supported words implies that one nonempty word has all powers
    supported. The theorem includes the construction of a synchronizing word. -/
theorem periodic_of_fixed_gap {α : Type} (alphabet : List α) (full : ∀ a, a ∈ alphabet)
    (allowed : List α → Prop)
    (factor : ∀ l w r, allowed (l ++ w ++ r) → allowed w)
    (nontrivial : ∃ w, w ≠ [] ∧ allowed w)
    (gap : Nat)
    (joinWords : ∀ u v, u ≠ [] → v ≠ [] → allowed u → allowed v →
      ∃ c : List α, c.length = gap ∧ allowed (u ++ c ++ v)) :
    ∃ period : List α, period ≠ [] ∧ ∀ j, allowed (wordPower period j) := by
  classical
  let Word := {x : List α // x ≠ [] ∧ allowed x}
  obtain ⟨s, hs, hs'⟩ := nontrivial
  haveI : Nonempty Word := ⟨⟨s, hs, hs'⟩⟩
  let bridges (u v : List α) := (wordsOfLength alphabet gap).filter
    (fun c => decide (allowed (u ++ c ++ v)))
  obtain ⟨⟨u,v⟩, minimal⟩ := nat_min_image (X := Word × Word)
    (fun p => (bridges p.1.val p.2.val).length)
  obtain ⟨b, hbGap, hb⟩ := joinWords u.val v.val u.property.1 v.property.1 u.property.2 v.property.2
  have hbList : b ∈ bridges u.val v.val := by
    apply List.mem_filter.mpr
    exact ⟨hbGap ▸ mem_wordsOfLength alphabet full b, decide_eq_true hb⟩
  let w := u.val ++ b ++ v.val
  have hw : w ≠ [] := by simp [w, u.property.1]
  have hwAllowed : allowed w := hb
  have synchronizes (l r : List α) (hl : allowed (l ++ w)) (hr : allowed (w ++ r)) :
      allowed (l ++ w ++ r) := by
    let extendedL : Word := ⟨l ++ u.val, by simp [u.property.1], by
      exact factor [] (l ++ u.val) (b ++ v.val) (by simpa [w, List.append_assoc] using hl)⟩
    let extendedR : Word := ⟨v.val ++ r, by simp [v.property.1], by
      exact factor (u.val ++ b) (v.val ++ r) [] (by simpa [w, List.append_assoc] using hr)⟩
    have sub : (bridges extendedL.val extendedR.val).Sublist (bridges u.val v.val) := by
      apply filter_mono_predicate
      intro c hc
      apply decide_eq_true
      apply factor l (u.val ++ c ++ v.val) r
      simpa [extendedL, extendedR, List.append_assoc] using of_decide_eq_true hc
    have same := sub.eq_of_length_le (minimal (extendedL, extendedR))
    rw [← same] at hbList
    have h := of_decide_eq_true (List.mem_filter.mp hbList).2
    simpa [extendedL, extendedR, w, List.append_assoc] using h
  obtain ⟨c, _, hcw⟩ := joinWords w w hw hw hwAllowed hwAllowed
  let period := w ++ c
  have powers (j : Nat) : allowed (wordPower period j ++ w) := by
    induction j with
    | zero => simpa [wordPower] using hwAllowed
    | succ j ih =>
      have h := synchronizes (wordPower period j) (c ++ w) ih (by simpa [List.append_assoc] using hcw)
      simpa [period, wordPower, List.append_assoc] using h
  exact ⟨period, by simp [period, hw], fun j => factor [] (wordPower period j) w (by simpa using powers j)⟩

end BDC.Periodic
