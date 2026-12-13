import BDC.RankProduct

/-! A stationary binary encoding of a four-letter process. A uniform position
in an eight-bit synchronizing block selects the initial clock phase. -/
namespace BDC.BinaryClock
open BDC.Cylinders Finset
noncomputable section

abbrev Letter := Fin 4
abbrev Phase := Fin 8
def code (a : Letter) : List Bool :=
  [true,true,true,false,decide (a.val%2=1),false,decide (2≤a.val),false]
def bit (a : Letter) (s : Phase) := (code a)[s.val]'(by simp [code])

def weight (law : List Letter → ℝ) (past : List Letter) (s : Phase) (a : Letter) : List Bool → ℝ
  | [] => law (past++[a])
  | b::w => if b=bit a s then
      if h : s.val+1<8 then weight law past ⟨s.val+1,h⟩ a w
      else ∑ a', weight law (past++[a]) 0 a' w
    else 0

def prob (law : List Letter → ℝ) (w : List Bool) : ℝ :=
  (∑ s : Phase,∑ a : Letter,weight law [] s a w)/8

private theorem wpos (law : List Letter → ℝ) (nn : ∀ L,0≤law L) (past : List Letter)
    (s : Phase) (a : Letter) (w : Word) : 0≤weight law past s a w := by
  induction w generalizing past s a with
  | nil => exact nn _
  | cons b w ih =>
    simp only [weight]
    split
    · split
      · exact ih ..
      · exact sum_nonneg fun _ _=>ih ..
    · rfl

private theorem next (law : List Letter → ℝ) (past : List Letter) (s : Phase)
    (a : Letter) (w : Word) :
    weight law past s a (false::w)+weight law past s a (true::w)=
    if h : s.val+1<8 then weight law past ⟨s.val+1,h⟩ a w
    else ∑ a',weight law (past++[a]) 0 a' w := by
  cases e : bit a s <;> simp [weight,e]

private theorem wright (law : List Letter → ℝ)
    (right : ∀ L, (∑ a,law (L++[a]))=law L)
    (past : List Letter) (s : Phase) (a : Letter) (w : Word) :
    weight law past s a (w++[false])+weight law past s a (w++[true])=weight law past s a w := by
  induction w generalizing past s a with
  | nil => rw [List.nil_append,List.nil_append,next];split <;> first | rfl | exact right _
  | cons b w ih =>
    simp only [List.cons_append,weight]
    split <;> try simp only [add_zero]
    split
    · exact ih .. 
    · rw [←sum_add_distrib];exact sum_congr rfl fun _ _=>ih ..

private theorem pref (law : List Letter → ℝ) (left : ∀ L, (∑ x,law (x::L))=law L)
    (past : List Letter) (s : Phase) (a : Letter) (w : Word) :
    (∑ x, weight law (x::past) s a w)=weight law past s a w := by
  induction w generalizing past s a with
  | nil => exact left _
  | cons b w ih =>
    simp only [weight]
    by_cases h : b=bit a s
    · simp only [h,if_true]
      by_cases good : s.val+1<8
      · simpa only [dif_pos good] using ih past ⟨s.val+1,good⟩ a
      · simp only [dif_neg good]
        rw [sum_comm]
        exact sum_congr rfl fun a' _=>ih ..
    · simp [h]

private theorem total_empty (law : List Letter → ℝ) (e : law []=1)
    (right : ∀ L, (∑ a,law (L++[a]))=law L) : prob law []=1 := by
  simp only [prob,weight,right,e];norm_num

private theorem left (law : List Letter → ℝ) (hl : ∀ L, (∑ x,law (x::L))=law L) (w : Word) :
    prob law (false::w)+prob law (true::w)=prob law w := by
  simp only [prob,←add_div,←Finset.sum_add_distrib,next]
  congr 1
  have last : ∑ a : Letter,∑ a',weight law [a] 0 a' w = ∑ a',weight law [] 0 a' w := by
    rw [sum_comm];exact sum_congr rfl fun a' _=>pref law hl [] 0 a' w
  simp [Fin.sum_univ_succ,Fin.val_succ,Fin.isValue] at last ⊢
  linarith only [last]

theorem stationary_source (law : List Letter → ℝ) (nn : ∀ L,0≤law L) (empty : law []=1)
    (hl : ∀ L,(∑ a,law (a::L))=law L) (hr : ∀ L,(∑ a,law (L++[a]))=law L) :
    ∃ P : Family, Stationary P ∧ ∀ w,mass P w=prob law w := by
  have pos (w) : 0≤prob law w := div_nonneg (sum_nonneg fun _ _=>sum_nonneg fun _ _=>wpos law nn ..) (by norm_num)
  have cut (w) : prob law (w++[false])+prob law (w++[true])=prob law w := by
    simp only [prob,←add_div,←Finset.sum_add_distrib,wright law hr]
  have bounded (w) : prob law w≤1 := by
    induction w using List.reverseRecOn with
    | nil => exact (total_empty law empty hr).le
    | append_singleton w b ih =>
      have c := cut w
      cases b <;> linarith only [ih,c,pos (w++[false]),pos (w++[true])]
  let P : Family := fun w => ⟨prob law w,pos w,bounded w⟩
  exact ⟨P,⟨total_empty law empty hr,fun w => (left law hl w).symm,fun w => (cut w).symm⟩,fun _=>rfl⟩

end
end BDC.BinaryClock
