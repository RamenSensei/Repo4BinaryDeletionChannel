import BDC.MaskWindow
import BDC.Buffers

/-! Side measurability and raw cylinder domination for the finite masked window. -/
namespace BDC.MaskedSide
open BDC.Channel BDC.MaskWindow BDC.Localization BDC.Cuts

private theorem middle_append {α : Type*} (u v : List α) (a b : Nat) (h : a+b ≤ u.length) :
    ((u++v).drop a).take b = (u.drop a).take b := by
  rw [List.take_drop,List.take_append_of_le_length h,← List.take_drop]

private theorem fragment_append (u v : Word) (e k : Nat) (hk : k≤e) (he : e≤u.length) :
    fragment (u++v) e k = fragment u e k :=
  middle_append u v _ _ (by omega)

private theorem ext_append (u v : Word) (f : Word → Bool) (a b t J w : Nat)
    (hab : a≤b) (hbt : b≤t) (ht : t≤u.length) :
    exteriorHit (u++v) f a b t J w ↔ exteriorHit u f a b t J w := by
  unfold exteriorHit
  apply exists_congr; intro o; apply exists_congr; intro k
  apply and_congr_right; intro _; apply and_congr_right; intro _; apply and_congr_right; intro _
  apply or_congr
  · apply and_congr_right; intro h; rw [fragment_append u v _ _ (by omega) (by omega)]
  · apply and_congr_right; intro h; rw [fragment_append u v _ _ (by omega) (by omega)]

/-- Every primitive failure is observable on the *outward* finite masked side.
The estimator itself remains a function of the full unmarked output and input. -/
theorem bad_on_side (d r α : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (Q : Word → ℝ)
    (A J : Nat) (u v : Sites) (hj : J ≤ initialRadius r u.length) (hpos : 0 < J) :
    Bad (plan d r α hr.le Q u.length A (raw (u++v)) (trace (u++v)))
      (truth r u.length A (u++v)) J ↔
    Bad (plan d r α hr.le Q u.length A (raw u) (trace u))
      (truth r u.length A u) J := by
  let t := u.length
  have fit := probe_fits hr hr1 t A J hj hpos
  have sr : startRaw r t A J + width A J ≤ t := by dsimp [startRaw,endRaw]; omega
  have se : startRaw r t A J ≤ endRaw r t J := Nat.sub_le ..
  have et : endRaw r t J ≤ t := Nat.sub_le ..
  have cnt_eq (k : Nat) (hk : k ≤ t) : cnt (u++v) k = cnt u k := by
    simp only [cnt,List.take_append_of_le_length hk]
  have raw_eq : ((raw (u++v)).drop (startRaw r t A J)).take (width A J) =
      ((raw u).drop (startRaw r t A J)).take (width A J) := by
    simp only [raw,List.map_append]; exact middle_append _ _ _ _ (by simpa [t] using sr)
  have cut_in : cnt u t ≤ (trace u).length := trace_le_prefix _ _
  have lt1 := count_mono se u
  have lt2 := count_mono et u
  change Bad (plan d r α hr.le Q t A (raw (u++v)) (trace (u++v))) (truth r t A (u++v)) J ↔
    Bad (plan d r α hr.le Q t A (raw u) (trace u)) (truth r t A u) J
  simp only [Bad,plan,truth,trace_append,cnt_eq t le_rfl,cnt_eq _ et,cnt_eq _ (se.trans et),raw_eq]
  rw [fragment_append _ _ _ _ (Nat.sub_le ..) (lt2.trans cut_in),ext_append _ _ _ _ _ _ _ _ lt1 lt2 cut_in]
  rw [raw_eq]

end BDC.MaskedSide
