import BDC.PhaseCharge

namespace BDC.PhaseCharge
open BDC.Channel BDC.Information BDC.Source BDC.CyclicGeometry BDC.RawGrid BDC.OldCharge
open BDC.SupportEdit BDC.Probe BDC.FiniteMixing BDC.ReverseCost
open BDC.Cylinders (Stationary Family)
open Fin.NatCast
open BDC.SeamBound (Stages Genuine)

theorem grid_of_stages {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P)
    (forward : Stages d hd1.le P) (backward : Stages d hd1.le (reversed P)) :
    ∃ D : ℝ, 0≤D ∧ ∀ (i : Fin S.h) (L n a b : Nat) (J : Word),
      S.G≤L → S.h∣L → S.h∣a → S.h∣b → S.h∣J.length →
      n=a+L+J.length+L+b → 0 < BDC.Cylinders.mass (S.phases i) J →
      ∑ x ∈ event (S.phases i) n a L J, ref (S.phases i) n x *
        (cutCost d (List.ofFn x.val) a+cutCost d (List.ofFn x.val) (a+(J.length+2*L))) ≤
        D*BDC.Cylinders.mass (S.phases i) J := by
  classical
  letI : NeZero S.h := ⟨S.positive.ne'⟩
  obtain ⟨D₁,h1,lc⟩ := left hd hd1 S forward
  obtain ⟨D₂,h2,rc⟩ := left hd hd1 S.reverse backward
  refine ⟨D₁+D₂,add_nonneg h1 h2,fun i L n a b J hL haL haa hab haJ hn hJ => ?_⟩
  let π := S.phases i
  let R := S.reverse.phases (-i : Fin S.h)
  have rev (w : Word) (al : S.h∣w.length) : BDC.Cylinders.mass R w.reverse=BDC.Cylinders.mass π w := by
    change BDC.Cylinders.mass (S.reverse.phases (-i : Fin S.h)) w.reverse=_
    rw [S.reverse_mass]
    simp only [List.length_reverse,Fin.natCast_eq_zero.mpr al,neg_neg,sub_zero,List.reverse_reverse,π]
  have revJ := rev J haJ
  have hnAlign : S.h ∣ n := hn ▸ dvd_add (dvd_add (dvd_add (dvd_add haa haL) haJ) haL) hab
  let T (x : Word) (t : Nat) := if (x.drop (a+L)).take J.length=J then cutCost d x t else 0
  let f (z : Word) : ℝ := if (z.drop (b+L)).take J.length=J.reverse then
    BDC.Cylinders.mass R z * cutCost d z b else 0
  have right' : (∑ x : Raw n, f (List.ofFn x)) ≤ D₂*BDC.Cylinders.mass π J := by
    have rr := rc (-i) n b L (L+a) J.reverse (by simp; omega) hab haL
      (by rw [S.reverse_h,List.length_reverse]; exact haJ) hL (revJ.symm ▸ hJ)
    change (∑ x : Raw n, if ((List.ofFn x).drop (b+L)).take J.reverse.length=J.reverse then marginal R n x * cutCost d (List.ofFn x) b else 0) ≤ D₂*BDC.Cylinders.mass R J.reverse at rr
    simpa only [f,List.length_reverse,marginal,revJ] using rr
  have ar (x : Raw n) : f (List.ofFn x).reverse = marginal π n x * T (List.ofFn x) (a+(J.length+2*L)) := by
    let w := List.ofFn x
    have len : w.length=a+L+J.length+L+b := by simpa [w] using hn
    have e : (w.reverse.drop (b+L)).take J.length = ((w.drop (a+L)).take J.length).reverse :=
      BDC.BothCharge.mirror a L _ b len
    have α : a+(J.length+2*L) ≤ w.length := by omega
    have cost := cost_reverse d w _ α
    rw [show w.length-(a+(J.length+2*L))=b by omega] at cost
    change (if (w.reverse.drop (b+L)).take J.length=J.reverse then
        BDC.Cylinders.mass R w.reverse*cutCost d w.reverse b else 0) = _
    simp only [e,List.reverse_inj,← cost,rev w (by simpa [w] using hnAlign)]
    simp [marginal,T,mul_ite,w]
  rw [← sum_flip n f] at right'
  simp_rw [ar] at right'
  have left' : (∑ x : Raw n, marginal π n x * T (List.ofFn x) a) ≤ D₁*BDC.Cylinders.mass π J := by
    simpa only [T,mul_ite,mul_zero] using lc i n a L (L+b) J (by omega) haa haL haJ hL hJ
  have eq : (∑ x ∈ event π n a L J, ref π n x * (cutCost d (List.ofFn x.val) a +
      cutCost d (List.ofFn x.val) (a+(J.length+2*L)))) =
      ∑ x : Atom π n, ref π n x * (T (List.ofFn x.val) a + T (List.ofFn x.val) (a+(J.length+2*L))) := by
    unfold event
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro x _
    simp only [coreAt,List.drop_drop,T]
    split <;> simp [*]
  rw [eq,sum_ref_stat π n (fun x => T (List.ofFn x) a + T (List.ofFn x) (a+(J.length+2*L)))]
  simp only [mul_add,Finset.sum_add_distrib,add_mul]
  exact add_le_add left' right'

theorem reverse_genuine {d : ℝ} (hd : 0≤d) (hd1 : d<1) (P : Family) (hP : Stationary P)
    (rel : Genuine d P) : Genuine d (reversed P) := by
  classical
  obtain ⟨A,B,q,hA,hB,hq,hq1,good⟩ := rel
  refine ⟨A,B,q,hA,hB,hq,hq1,fun m => ?_⟩
  let Q := BDC.Thinning.retained d P
  let R := reversed P
  let F (u y : Word) : ℝ := @ite ℝ (Passes d (1-d) 1 Q m u y) (Classical.propDecidable _) 0 1
  let G (u y : Word) : ℝ := @ite ℝ (Passes d (1-d) 1 (BDC.Thinning.retained d R) m u y) (Classical.propDecidable _) 0 1
  have inv (u y : Word) : G u.reverse y.reverse=F u y := by
    simp [F,G,Passes,R,Q,BDC.Thinning.retained_reverse hd hd1 P hP,row_reverse]
  have rev (w : Word) : expect d (1-d) w.reverse (G w.reverse)=expect d (1-d) w (F w) := by
    have eq (z : Word) : G w.reverse z=F w z.reverse := by simpa using inv w z.reverse
    rw [show G w.reverse = (fun z => F w z.reverse) from funext eq]
    exact expect_reverse d (1-d) w (F w)
  let H (w : Word) := BDC.Cylinders.mass R w * expect d (1-d) w (G w)
  change (∑ x : Raw (m*A), H (List.ofFn x)) ≤ _
  rw [← sum_flip (m*A) H]
  simpa only [H,rev,R,BDC.Cylinders.mass,reversed,List.reverse_reverse,F,Q,marginal] using good m

theorem grid_of_genuine {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P)
    (hP : Stationary P) (letters : ∀ b : Bool, 0<BDC.Cylinders.mass P [b])
    (rel : Genuine d P) :
    ∃ D : ℝ, 0≤D ∧ ∀ (i : Fin S.h) (L n a b : Nat) (J : Word),
      S.G≤L → S.h∣L → S.h∣a → S.h∣b → S.h∣J.length →
      n=a+L+J.length+L+b → 0 < BDC.Cylinders.mass (S.phases i) J →
      ∑ x ∈ event (S.phases i) n a L J, ref (S.phases i) n x *
        (cutCost d (List.ofFn x.val) a+cutCost d (List.ofFn x.val) (a+(J.length+2*L))) ≤
        D*BDC.Cylinders.mass (S.phases i) J :=
  grid_of_stages hd hd1 S (S.stages hd hd1 hP letters rel)
    (S.reverse.stages hd hd1 (stationary_reverse P hP)
      (fun b => by simpa [BDC.Cylinders.mass,reversed] using letters b) (reverse_genuine hd.le hd1 P hP rel))

end BDC.PhaseCharge
