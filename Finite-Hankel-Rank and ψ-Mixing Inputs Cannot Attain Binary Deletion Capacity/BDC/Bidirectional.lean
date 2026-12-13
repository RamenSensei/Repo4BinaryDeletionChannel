import BDC.PhaseEstimator
import BDC.PhaseGridCharge
import Mathlib.Data.Fin.Rev

/-! TIT (4) for both orientations of the cut estimator, stated on the original
raw word and unmarked trace even for the right-looking estimator. -/
namespace BDC.Bidirectional
open BDC.Channel BDC.Information BDC.Localization BDC.MaskWindow BDC.CoreCondition BDC.Estimator
open BDC.CyclicGeometry BDC.FiniteMixing BDC.Source BDC.PhaseFull
open BDC.Cylinders (Stationary Family)
open Fin.NatCast
noncomputable section

abbrev Decoder := Nat → Word → Word → Nat

def err (dec : Decoder) (t : Nat) (s : Sites) :=
  errorSize (dec t (raw s) (trace s)) (cnt s t)

def rightDecoder {d : ℝ} (hd1 : d≤1) (P : Family) (A : ℕ) : Decoder :=
  fun t x y => y.length - estimate d hd1 (reversed P) A (x.length-t) x.reverse y.reverse

private def flip {n : ℕ} (x : Raw n) : Raw n := fun i => x i.rev
private theorem flip_twice {n : ℕ} (x : Raw n) : flip (flip x)=x := by funext j;simp [flip]
private def perm (n : ℕ) : Equiv.Perm (Raw n × Raw n) := {
  toFun := fun z => (flip z.1,flip z.2)
  invFun := fun z => (flip z.1,flip z.2)
  left_inv := fun z => by simp [flip_twice]
  right_inv := fun z => by simp [flip_twice] }

private theorem flip_list {α : Type*} {n : ℕ} (f : Fin n → α) :
    List.ofFn (fun j => f j.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem <;> simp [Fin.rev,List.getElem_reverse]
  intro i hi;congr 1;apply Fin.ext;dsimp;omega

private theorem flip_sites {n : ℕ} (z : Raw n × Raw n) :
    sites ((perm n z).1) ((perm n z).2) = (sites z.1 z.2).reverse :=
  flip_list (fun i => (z.1 i,z.2 i))

private def revIndex {P : Family} (S : System P) (i : Fin S.h) (n : ℕ) : Fin S.h :=
  letI : NeZero S.h := ⟨S.positive.ne'⟩
  (-i-(n:Fin S.h))

private theorem law_flip {P : Family} (S : System P) (i : Fin S.h) (n : ℕ) (d r : ℝ)
    (z : Raw n × Raw n) :
    maskLaw (marginal (S.reverse.phases (revIndex S i n)) n) d r (perm n z) =
    maskLaw (marginal (S.phases i) n) d r z := by
  letI : NeZero S.h := ⟨S.positive.ne'⟩
  have a : marginal (S.reverse.phases (revIndex S i n)) n (flip z.1) = marginal (S.phases i) n z.1 := by
    unfold marginal
    rw [S.reverse_mass,List.length_ofFn,show List.ofFn (flip z.1)=(List.ofFn z.1).reverse from flip_list z.1,List.reverse_reverse]
    congr 2;change -(-i-(n:Fin S.h))-(n:Fin S.h)=i;abel
  have b : maskWeight d r (flip z.2)=maskWeight d r z.2 := Equiv.prod_comp Fin.revPerm (fun j => if z.2 j then r else d)
  exact congrArg₂ (·*·) a b

private theorem transfer {Ω : Type*} [Fintype Ω] (e : Equiv.Perm Ω) {w v : Ω → ℝ}
    (h : ∀ x, v (e x)=w x) (hw : ∀ x, 0≤w x) {F G : Ω → Prop}
    (inc : ∀ x, F x → G (e x)) : mass w F ≤ mass v G := by
  classical
  unfold mass
  rw [← Equiv.sum_comp e (fun x => if G x then v x else 0)]
  apply Finset.sum_le_sum;intro x _
  by_cases f : F x <;> by_cases g : G (e x) <;> simp_all [←h]

private theorem transfer_eq {Ω : Type*} [Fintype Ω] (e : Equiv.Perm Ω) {w v : Ω → ℝ}
    (h : ∀ x, v (e x)=w x) {F G : Ω→Prop} (eq : ∀ x, F x ↔ G (e x)) : mass v G=mass w F := by
  classical
  unfold mass;rw [←Equiv.sum_comp e (fun x => if G x then v x else 0)]
  exact Finset.sum_congr rfl fun x _ => by simp only [←eq,h]

private theorem given_flip {Ω : Type*} [Fintype Ω] (e : Equiv.Perm Ω) {w v : Ω → ℝ}
    (h : ∀ x, v (e x)=w x) {F G : Ω→Prop} (eq : ∀ x, F x ↔ G (e x)) (x : Ω) :
    givenCore v G (e x)=givenCore w F x := by
  classical
  simp only [givenCore,←eq,h,transfer_eq e h eq]

private theorem core_flip (a g k b : ℕ) (s : Sites) (len : s.length=a+g+k+b) (v : Raw k) :
    core (a+g) k (flip v) s.reverse ↔ core b k v s := by
  have mirror : (s.reverse.drop (a+g)).take k=((s.drop b).take k).reverse := by
    rw [List.drop_reverse,List.take_reverse,List.length_take,List.take_drop]
    have h : s.length-(a+g)=b+k := by omega
    rw [h];congr 2 <;> omega
  unfold core
  rw [mirror,show List.ofFn (flip v)=(List.ofFn v).reverse from flip_list v]
  simp [raw]

private theorem error_flip {d : ℝ} (hd1 : d≤1) (P : Family) (A t : ℕ) (s : Sites) :
    err (rightDecoder hd1 P A) t s ≤ error d hd1 (reversed P) A (s.length-t) s.reverse := by
  have ct : cnt s.reverse (s.length-t) + cnt s t = (trace s).length := by
    have split := congrArg List.length (trace_append (s.take t) (s.drop t))
    simp only [List.take_append_drop,List.length_append] at split
    rw [cnt,List.take_reverse,show s.length-(s.length-t) = min t s.length by omega,← List.drop_eq_drop_min]
    simp only [trace,List.filterMap_reverse,List.length_reverse,cnt] at *;omega
  unfold err rightDecoder error
  simp only [raw,List.map_reverse,List.length_map,trace,List.filterMap_reverse] at *
  unfold errorSize;omega

abbrev lawAt {P : Family} (S : System P) (d : ℝ) (i : Fin S.h) (n : ℕ) :=
  maskLaw (marginal (S.phases i) n) d (1-d)

def Tail {P : Family} (S : System P) (d : ℝ) (right : Bool) (dec : Decoder) (B b : ℝ) : Prop :=
  (∀ (i : Fin S.h) (n t : ℕ), t≤n → ∀ u : ℝ, 0≤u →
    mass (lawAt S d i n) (fun z => u < (err dec t (sites z.1 z.2):ℝ)) ≤ B*Real.exp (-b*u)) ∧
  ∀ (i : Fin S.h) (a g k l : ℕ), S.h+S.G≤g → ∀ v : Raw k,
    let n := a+g+k+l
    let t := if right then n-a else a
    let W := fun z : Raw n × Raw n => core (if right then l else a+g) k v (sites z.1 z.2)
    let w := lawAt S d i n
    0<mass w W → ∀ u : ℝ, 0≤u →
      mass (givenCore w W) (fun z => u < (err dec t (sites z.1 z.2):ℝ)) ≤ B*Real.exp (-b*u)

private theorem left_tail {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P)
    (hP : Stationary P) (letters : ∀ b : Bool, 0<BDC.Cylinders.mass P [b])
    (rate : 0<BDC.Rate.rate d P) :
    ∃ (A : ℕ) (B b : ℝ), 0<A ∧ 0<B ∧ 0<b ∧ Tail S d false (estimate d hd1.le P A) B b := by
  obtain ⟨A,B,b,ha,hB,hb,plain,condition⟩ := PhaseEstimator.one_sided hd hd1 S hP letters rate
  refine ⟨A,B,b,ha,hB,hb,plain,?_⟩
  intro i a g k l hg v
  dsimp only
  intro h u hu
  apply condition i a g k l hg v _ u hu
  rw [←PhaseFull.core_probability (d:=d) (r:=1-d) (by ring) S i a g k l v];exact h

private theorem right_tail {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P)
    (hP : Stationary P) (letters : ∀ b : Bool, 0<BDC.Cylinders.mass P [b])
    (rate : 0<BDC.Rate.rate d P) :
    ∃ (A : ℕ) (B b : ℝ), 0<A ∧ 0<B ∧ 0<b ∧ Tail S d true (rightDecoder hd1.le P A) B b := by
  obtain ⟨A,B,b,ha,hB,hb,plain,condition⟩ := left_tail hd hd1 S.reverse (stationary_reverse P hP)
    (fun bit => by simpa [BDC.Cylinders.mass,reversed] using letters bit)
    (by simpa only [BDC.ReverseCost.rate_reverse] using rate)
  have incl (n t : ℕ) (u : ℝ) (z : Raw n × Raw n) (hu : u < (err (rightDecoder hd1.le P A) t (sites z.1 z.2):ℝ)) :
      u < (err (estimate d hd1.le (reversed P) A) (n-t) (sites ((perm n z).1) ((perm n z).2)):ℝ) := by
    rw [flip_sites]
    apply hu.trans_le
    exact_mod_cast (show err _ t _ ≤ err _ (n-t) _ by simpa only [error,err,sites,List.length_ofFn] using error_flip hd1.le P A t (sites z.1 z.2))
  refine ⟨A,B,b,ha,hB,hb,?_,?_⟩
  · intro i n t ht u hu
    exact (transfer (perm n) (law_flip S i n d (1-d)) (law_nonneg hd.le (sub_nonneg.mpr hd1.le) _ n)
      (incl n t u)).trans (plain (revIndex S i n) n (n-t) (Nat.sub_le ..) u hu)
  · intro i a g k l hg v
    let n := a+g+k+l
    let w := lawAt S d i n
    let q := lawAt S.reverse d (revIndex S i n) n
    let W := fun z : Raw n × Raw n => core l k v (sites z.1 z.2)
    let V := fun z : Raw n × Raw n => core (a+g) k (flip v) (sites z.1 z.2)
    have eq (z : Raw n × Raw n) : W z ↔ V (perm n z) := by
      unfold W V;rw [flip_sites];exact (core_flip a g k l _ List.length_ofFn v).symm
    have f (z) : q (perm n z)=w z := law_flip S i n d (1-d) z
    dsimp only
    intro pos u hu
    change 0<mass w W at pos
    have pv : 0<mass q V := (transfer_eq (perm n) f eq) ▸ pos
    have h := condition (revIndex S i n) a g k l hg (flip v) pv u hu
    change mass (givenCore w W) (fun z => u < (err (rightDecoder hd1.le P A) (n-a) (sites z.1 z.2):ℝ)) ≤ _
    apply le_trans _ h
    apply transfer (perm n) (given_flip (perm n) f eq)
    · intro z;unfold givenCore;split <;> first | exact div_nonneg (law_nonneg hd.le (sub_nonneg.mpr hd1.le) _ _ z) pos.le | rfl
    · have sub : n-(n-a)=a := by dsimp [n];omega
      simpa only [sub,Bool.false_eq_true,if_false] using incl n (n-a) u

/-- Both concrete estimators act on exactly the raw input and the original,
unmarked output. Their constants are uniform over all cuts and rare cores. -/
theorem tails {d : ℝ} (hd : 0<d) (hd1 : d<1) {P : Family} (S : System P)
    (hP : Stationary P) (letters : ∀ b : Bool, 0<BDC.Cylinders.mass P [b]) (rate : 0<BDC.Rate.rate d P) :
    ∀ right : Bool, ∃ (A : ℕ) (B b : ℝ), 0<A ∧ 0<B ∧ 0<b ∧
      Tail S d right (if right then rightDecoder hd1.le P A else estimate d hd1.le P A) B b := by
  intro right
  cases right
  · exact left_tail hd hd1 S hP letters rate
  · exact right_tail hd hd1 S hP letters rate

end
end BDC.Bidirectional
