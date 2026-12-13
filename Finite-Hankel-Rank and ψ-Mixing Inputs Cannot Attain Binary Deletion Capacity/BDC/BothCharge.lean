import BDC.OldCharge
import BDC.ReverseCost

/-! Charges for both boundaries of each eligible cell in the actual old grid. -/
namespace BDC.BothCharge
open BDC.Channel BDC.Information BDC.Localization BDC.Source BDC.RawGrid BDC.OldCharge
open BDC.SupportEdit BDC.Probe BDC.FiniteMixing BDC.ReverseCost
open BDC.Cylinders (Stationary Family)

theorem mirror {x : Word} (a L k b : Nat) (hx : x.length=a+L+k+L+b) :
    (x.reverse.drop (b+L)).take k = (((x.drop (a+L)).take k)).reverse := by
  rw [List.drop_reverse,List.take_reverse,List.length_take,List.take_drop]
  have h : x.length-(b+L)=a+L+k := by omega
  rw [h]; congr 2 <;> omega

/-- Uniform joint charge for the two cut posteriors of a supported fixed old
core on the actual finite raw grid. Both costs refer to the unmarked original
whole-row trace and their sum is integrated only over the old eligibility event. -/
theorem grid_old {d : ℝ} (hd : 0<d) (hd1 : d<1) (P : Family) (hP : Stationary P)
    (g₀ : Nat) {c C : ℝ} (hc : 0<c) (hc1 : c≤1) (hC : 1≤C) (bounds : ProductBounds P g₀ c C)
    (letters : ∀ b : Bool, 0 < BDC.Cylinders.mass P [b]) (hRate : 0 < BDC.Rate.rate d P) :
    ∃ D : ℝ, 0≤D ∧ ∀ L≥g₀, ∀ n a b (J : Word), n = a+L+J.length+L+b → 0 < BDC.Cylinders.mass P J →
      ∑ x ∈ event P n a L J, ref P n x * (cutCost d (List.ofFn x.val) a +
        cutCost d (List.ofFn x.val) (a+(J.length+2*L))) ≤ D*BDC.Cylinders.mass P J := by
  classical
  let R := reversed P
  have rLetters (b : Bool) : 0<BDC.Cylinders.mass R [b] := by
    simpa [R,BDC.Cylinders.mass,reversed] using letters b
  have rRate : 0<BDC.Rate.rate d R := by rw [show R = reversed P from rfl,rate_reverse]; exact hRate
  obtain ⟨D₁,h1,left⟩ := left_charge hd hd1 P hP g₀ hc hc1 hC bounds letters hRate
  obtain ⟨D₂,h2,right⟩ := left_charge hd hd1 R (stationary_reverse P hP) g₀ hc hc1 hC
    (reverse_bounds P bounds) rLetters rRate
  refine ⟨D₁+D₂,add_nonneg h1 h2,fun L hL n a b J hn hJ => ?_⟩
  let T (x : Word) (t : Nat) := if (x.drop (a+L)).take J.length=J then cutCost d x t else 0
  let f (z : Word) : ℝ := if (z.drop (b+L)).take J.length=J.reverse then
    BDC.Cylinders.mass R z * cutCost d z b else 0
  have right' : (∑ x : Raw n, f (List.ofFn x)) ≤ D₂*BDC.Cylinders.mass P J := by
    have rr := right n b L (L+a) J.reverse (by simp; omega) hL (by simpa [R,BDC.Cylinders.mass,reversed] using hJ)
    simpa only [f,List.length_reverse,marginal,R,reversed,BDC.Cylinders.mass,List.reverse_reverse] using rr
  have ar (x : Raw n) : f (List.ofFn x).reverse = marginal P n x * T (List.ofFn x) (a+(J.length+2*L)) := by
    let w := List.ofFn x
    have len : w.length=a+L+J.length+L+b := by simpa [w] using hn
    have e : (w.reverse.drop (b+L)).take J.length = ((w.drop (a+L)).take J.length).reverse := mirror a L _ b len
    have α : a+(J.length+2*L) ≤ w.length := by omega
    have cost := cost_reverse d w _ α
    rw [show w.length-(a+(J.length+2*L))=b by omega] at cost
    change (if (w.reverse.drop (b+L)).take J.length=J.reverse then
        BDC.Cylinders.mass R w.reverse*cutCost d w.reverse b else 0) = _
    simp only [e,List.reverse_inj,← cost]
    change (if (w.drop (a+L)).take J.length=J then BDC.Cylinders.mass P w.reverse.reverse*cutCost d w (a+(J.length+2*L)) else 0) =
      BDC.Cylinders.mass P w*(if (w.drop (a+L)).take J.length=J then cutCost d w (a+(J.length+2*L)) else 0)
    simp [mul_ite]
  rw [← sum_flip n f] at right'
  simp_rw [ar] at right'
  have left' : (∑ x : Raw n, marginal P n x * T (List.ofFn x) a) ≤ D₁*BDC.Cylinders.mass P J := by
    simpa only [T,mul_ite,mul_zero] using left n a L (L+b) J (by omega) hL hJ
  have eq : (∑ x ∈ event P n a L J, ref P n x * (cutCost d (List.ofFn x.val) a +
      cutCost d (List.ofFn x.val) (a+(J.length+2*L)))) =
      ∑ x : Atom P n, ref P n x * (T (List.ofFn x.val) a + T (List.ofFn x.val) (a+(J.length+2*L))) := by
    unfold event
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro x _
    simp only [coreAt,List.drop_drop,T]
    split <;> simp [*]
  rw [eq,sum_ref_stat P n (fun x => T (List.ofFn x) a + T (List.ofFn x) (a+(J.length+2*L)))]
  simp only [mul_add,Finset.sum_add_distrib,add_mul]
  exact add_le_add left' right'

end BDC.BothCharge
