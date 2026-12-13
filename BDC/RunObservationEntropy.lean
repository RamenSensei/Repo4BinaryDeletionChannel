import BDC.EntropyMaps

/-! Entropy of a deterministically observed finite experiment. Its observations
may be ordinary words or natural lengths, without an artificial ambient cap. -/
namespace BDC.RunObservationEntropy
open BDC.Subadditivity BDC.RowSplit BDC.EntropyMaps Finset
open scoped Classical
noncomputable section

variable {X Y A B C : Type} [Fintype X] [Fintype Y]

def fiber [DecidableEq A] (q : X → ℝ) (F : X → A) (x : X) := push F q (F x)
def obsH [DecidableEq A] (q : X → ℝ) (F : X → A) :=
  -(∑ x, q x * Real.log (fiber q F x)) / Real.log 2

theorem agrees_finite [Fintype A] [DecidableEq A] (q : X → ℝ) (F : X → A) :
    obsH q F=entropy (push F q) := by
  simp only [obsH,fiber,entropy,Real.negMulLog,neg_mul,sum_neg_distrib,weighted]

theorem same [DecidableEq A] [DecidableEq B] (q : X → ℝ) (F : X → A) (G : X → B)
    (eq : ∀ x y, F x=F y ↔ G x=G y) : obsH q F=obsH q G := by
  simp only [obsH,fiber,push,eq]

theorem renumber [DecidableEq A] (e : X ≃ Y) (q : Y → ℝ) (F : Y → A) :
    obsH q F=obsH (fun x => q (e x)) (fun x => F (e x)) := by
  unfold obsH fiber push
  rw [←e.sum_comp]
  congr 2
  apply sum_congr rfl
  intro x _
  congr 2
  exact (e.sum_comp _).symm

theorem constant [DecidableEq A] (q : X → ℝ) (a : A) (qt : ∑ x,q x=1) : obsH q (fun _=>a)=0 := by
  simp [obsH,fiber,push,qt]

private theorem hpair [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (p : X → ℝ) (q : Y → ℝ) (F : X → A) (G : Y → B) :
    push (fun xy : X×Y => (F xy.1,G xy.2)) (fun xy => p xy.1*q xy.2) =
      fun ab => push F p ab.1 * push G q ab.2 := by
  funext ab
  simp only [push,Fintype.sum_prod_type,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
  by_cases a : F y=ab.1 <;> by_cases b : G x=ab.2 <;> simp [Prod.ext_iff,a,b]

/-- Independent parts whose observations can both be recovered contribute
additively to the entropy, even for an infinite observation alphabet. -/
theorem product [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (p : X → ℝ) (q : Y → ℝ) (pt : ∑ x,p x=1) (qt : ∑ y,q y=1)
    (F : X → A) (G : Y → B) (T : X×Y → C)
    (recover : ∀ xy uv,T xy=T uv ↔ F xy.1=F uv.1 ∧ G xy.2=G uv.2) :
    obsH (fun xy : X×Y => p xy.1*q xy.2) T=obsH p F+obsH q G := by
  let f (x:X) : Set.range F := ⟨F x,x,rfl⟩
  let g (y:Y) : Set.range G := ⟨G y,y,rfl⟩
  let := Fintype.ofFinite (Set.range F)
  let := Fintype.ofFinite (Set.range G)
  have t := same (fun xy : X×Y => p xy.1*q xy.2) T (fun xy => (f xy.1,g xy.2)) (fun x y => by
    simpa [f,g,Prod.ext_iff,Subtype.ext_iff] using recover x y)
  have ff := same p F f (fun _ _ => by simp [f,Subtype.ext_iff]); have gg := same q G g (fun _ _ => by simp [g,Subtype.ext_iff])
  rw [t,ff,gg,agrees_finite,agrees_finite,agrees_finite,hpair,
    entropy_product _ _ ((sum_push f _).trans pt) ((sum_push g _).trans qt)]

private theorem concave {D : Type} [Fintype D] (p : X → ℝ) (K : X → D → ℝ)
    (pn : ∀ x,0≤p x) (pt : ∑ x,p x=1) (kn : ∀ x d,0≤K x d) :
    ∑ x,p x*entropy (K x) ≤ entropy (fun d => ∑ x,p x*K x d) := by
  have j (d:D) : ∑ x,p x*Real.negMulLog (K x d) ≤ Real.negMulLog (∑ x,p x*K x d) := by
    simpa only [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum
      (fun x (_ : x∈univ) => pn x) pt (fun x (_ : x∈univ) => kn x d)
  simp only [entropy,div_eq_mul_inv,←mul_assoc,←sum_mul,mul_sum]
  rw [sum_comm]
  exact mul_le_mul_of_nonneg_right (sum_le_sum (fun d _ => j d)) (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))

/-- Conditioning on the first independent coordinate decreases entropy. -/
theorem conditioning [DecidableEq C] (p : X → ℝ) (q : Y → ℝ) (T : X×Y → C)
    (pn : ∀ x,0≤p x) (pt : ∑ x,p x=1) (qn : ∀ y,0≤q y) :
    ∑ x,p x*obsH q (fun y => T (x,y)) ≤ obsH (fun xy : X×Y => p xy.1*q xy.2) T := by
  let t (xy : X×Y) : Set.range T := ⟨T xy,xy,rfl⟩
  let := Fintype.ofFinite (Set.range T)
  have eq := same (fun xy : X×Y => p xy.1*q xy.2) T t (fun _ _ => by simp [t,Subtype.ext_iff])
  have fixed (x:X) := same q (fun y => T (x,y)) (fun y => t (x,y)) (fun _ _ => by simp [t,Subtype.ext_iff])
  rw [eq,agrees_finite]
  simp_rw [fixed,agrees_finite]
  let K (x:X) := push (fun y=>t (x,y)) q
  have law : push t (fun xy : X×Y => p xy.1*q xy.2) = fun v => ∑ x,p x*K x v := by
    funext v;simp only [K,push,Fintype.sum_prod_type,mul_sum,mul_ite,mul_zero]
  rw [law]
  exact concave p K pn pt (fun x v => sum_nonneg fun y _ => by dsimp [K,push];split <;> first | exact qn _ | rfl)

/-- Applying an injective observation to each outcome preserves entropy. -/
theorem injective [DecidableEq A] (q : X → ℝ) (F : X → A) (inj : Function.Injective F) : obsH q F=entropy q := by
  have e := same q F id (fun x y => inj.eq_iff)
  rw [e,agrees_finite]
  have eq : push id q = q := by funext x;simp [push]
  rw [eq]

theorem of_expectations [DecidableEq A] (p : X → ℝ) (q : Y → ℝ) (F : X → A) (G : Y → A)
    (eq : ∀ h : A → ℝ,(∑ x,p x*h (F x))=∑ y,q y*h (G y)) : obsH p F=obsH q G := by
  have fibers (a:A) : push F p a = push G q a := by
    simpa [push,mul_ite] using eq (fun v => if v=a then 1 else 0)
  unfold obsH fiber
  simp only [fibers,eq (fun a => Real.log (push G q a))]

end
end BDC.RunObservationEntropy
