import BDC.RankProduct
import BDC.ShiftAverage
import BDC.Source

/-! Independent regeneration at raw sites. A state is an unnormalized future
word law. Before each observed letter the old history is discarded with
probability θ and replaced by an independent copy of the stationary source. -/
namespace BDC.Reset
open BDC.Cylinders BDC.Source BDC.ShiftAverage Finset Filter
open scoped Topology
noncomputable section

abbrev W := Word → ℝ
variable (p : W) (θ : ℝ)
def step (b : Bool) (f : W) (w : Word) : ℝ := (1-θ)*f (b::w)+θ*f [] * p (b::w)
def state (f : W) : Word → W
  | [] => f
  | b::w => state (step p θ b f) w
def read (f : W) (w : Word) := state p θ f w []
theorem step_add (b) (f g : W) : step p θ b (f+g) = step p θ b f + step p θ b g := by
  funext w;simp [step];ring
theorem step_smul (b) (c : ℝ) (f : W) : step p θ b (c • f) = c • step p θ b f := by
  funext w;simp [step];ring
theorem read_add (f g : W) (w : Word) : read p θ (f+g) w=read p θ f w+read p θ g w := by
  induction w generalizing f g with
  | nil => rfl
  | cons b w ih => change read p θ (step p θ b (f+g)) w=_;rw [step_add,ih];rfl
theorem read_smul (c : ℝ) (f : W) (w : Word) : read p θ (c • f) w=c*read p θ f w := by
  induction w generalizing f with
  | nil => rfl
  | cons b w ih => change read p θ (step p θ b (c • f)) w=_;rw [step_smul,ih];rfl

theorem state_append (f : W) (u v : Word) : state p θ f (u++v)=state p θ (state p θ f u) v := by
  induction u generalizing f with
  | nil => rfl
  | cons b u ih => exact ih _

def RightLaw (f : W) := ∀ w, f w=f (w++[false])+f (w++[true])
theorem step_right (hp : RightLaw p) {f : W} (hf : RightLaw f) (b) : RightLaw (step p θ b f) := by
  intro w;unfold step;rw [hf (b::w),hp (b::w)];simp only [List.cons_append];ring

theorem step_mono {f g : W} (le : f ≤ g) (hp : 0≤p) (h0 : 0≤θ) (h1 : θ≤1) (b) :
    step p θ b f ≤ step p θ b g := by
  intro w;exact add_le_add (mul_le_mul_of_nonneg_left (le _) (by linarith))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le _) h0) (hp _))

theorem read_mono {f g : W} (le : f ≤ g) (hp : 0≤p) (h0 : 0≤θ) (h1 : θ≤1) (w) :
    read p θ f w ≤ read p θ g w := by
  induction w generalizing f g with
  | nil => exact le []
  | cons b w ih => exact ih (step_mono _ _ le hp h0 h1 b)

theorem read_nn {f : W} (hf : 0≤f) (hp : 0≤p) (h0 : 0≤θ) (h1 : θ≤1) (w) : 0≤read p θ f w := by
  have eq := read_smul p θ 0 f w
  simp only [zero_smul,zero_mul] at eq
  exact eq ▸ read_mono p θ hf hp h0 h1 w

theorem read_right (P : Family) (hP : Stationary P) {f : W} (hf : RightLaw f) :
    RightLaw (read (mass P) θ f) := by
  intro w; induction w generalizing f with
  | nil =>
    change f []=step _ θ false f []+step _ θ true f []
    have l := hf [];have r := hP.2.1 []
    simp only [List.nil_append,hP.1] at *
    unfold step; nlinarith [congrArg (fun x=>θ*f []*x) r,congrArg (fun x=>θ*x) l]
  | cons b w ih => exact ih (step_right _ _ hP.2.2 hf b)

def family (P : Family) (hP : Stationary P) (h0 : 0≤θ) (h1 : θ≤1) : Family := fun w=>by
  let f := read (mass P) θ (mass P)
  have nn (v) : 0≤f v := read_nn _ _ (fun t=>(P t).property.1) (fun t=>(P t).property.1) h0 h1 v
  have rt : RightLaw f := read_right _ _ hP hP.2.2
  refine ⟨f w, nn w,?_⟩
  induction w using List.reverseRecOn with
  | nil => exact hP.1.le
  | append_singleton w b ih =>
    have e := rt w
    cases b <;> linarith [nn (w++[false]),nn (w++[true])]

theorem stationary (P : Family) (hP : Stationary P) (h0 : 0≤θ) (h1 : θ≤1) :
    Stationary (family θ P hP h0 h1) := by
  let p:=mass P
  have eq : step p θ false p + step p θ true p=p := by
    funext w;change step _ _ _ _ _+step _ _ _ _ _=_
    dsimp [step,p];rw [hP.1];linarith [hP.2.1 w,congrArg (fun x=>θ*x) (hP.2.1 w)]
  exact ⟨hP.1,fun w=>(congrArg (fun f=>read p θ f w) eq).symm.trans (read_add ..),read_right _ _ hP hP.2.2⟩

private theorem first (P : Family) (hP : Stationary P) (b : Bool) :
    step (mass P) θ b (mass P)=(fun v=>mass P (b::v)) := by
  funext v;rw [step,hP.1];ring

private theorem expand (P : Family) (hP : Stationary P) (f : W) (w : Word) :
    read (mass P) θ f w = (1-θ)^w.length*f w + ∑ i : Fin w.length,
      θ*(1-θ)^i.val * f (w.take i.val) * read (mass P) θ (mass P) (w.drop i.val) := by
  induction w generalizing f with
  | nil => simp [read,state]
  | cons b w ih =>
    let p:=mass P
    let fb : W := fun v=>f (b::v)
    have st : step p θ b f = (1-θ) • fb + (θ*f []) • (fun v=>p (b::v)) := by funext v;rfl
    change read p θ (step p θ b f) w=_
    rw [st,read_add,read_smul,read_smul,ih fb]
    rw [List.length_cons,Fin.sum_univ_succ]
    simp only [Fin.val_succ,Fin.val_zero,List.take_zero,List.drop_zero,pow_zero,mul_one,List.take_succ_cons,
      List.drop_succ_cons,pow_succ]
    have cons : read p θ p (b::w)=read p θ (fun v=>p (b::v)) w := by
      change read p θ (step p θ b p) w=_;rw [first _ P hP b]
    rw [cons]
    dsimp only [fb,p]
    ring_nf
    simp only [Finset.mul_sum,Finset.sum_mul];ring_nf
    rw [Finset.sum_sub_distrib];ring

theorem renewal (P : Family) (hP : Stationary P) (h0 : 0≤θ) (h1 : θ≤1) (b : Bool) (w : Word) :
    mass (family θ P hP h0 h1) (b::w) = (1-θ)^w.length*mass P (b::w) + ∑ i : Fin w.length,
      θ*(1-θ)^i.val * mass P ((b::w).take (i.val+1)) * mass (family θ P hP h0 h1) ((b::w).drop (i.val+1)) := by
  change read (mass P) θ (step (mass P) θ b (mass P)) w=_
  rw [first _ P hP b];exact expand θ P hP _ w

end
end BDC.Reset
