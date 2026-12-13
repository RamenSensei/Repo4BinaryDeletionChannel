import BDC.RunObservationEntropy
import BDC.AlternatingEntropyDefinitions

namespace BDC.PositiveRunGroups
open BDC.AlternatingEntropy BDC.RunObservationEntropy BDC.RowSplit BDC.Subadditivity Finset
open scoped Classical
noncomputable section

def iid {S : Type} (p : S → ℝ) (n : ℕ) (a : Fin n → S) := ∏ i,p (a i)

theorem total {S : Type} [Fintype S] (p : S→ℝ) (pt : ∑ s,p s=1) (n : ℕ) : ∑ a,iid p n a=1 := by
  simp only [iid,←Fintype.prod_sum (fun (_:Fin n) (s:S) => p s),pt,prod_const_one]

theorem nonneg {S : Type} (p : S→ℝ) (pn : ∀ s,0≤p s) (n : ℕ) (a : Fin n→S) : 0 ≤ iid p n a := prod_nonneg fun i _=>pn _

theorem sum_cons {S : Type} [Fintype S] (p : S → ℝ) (n : ℕ) (f : (Fin (n+1)→S)→ℝ) :
    ∑ a,iid p _ a*f a = ∑ s,p s * ∑ a,iid p _ a*f (Fin.cons s a) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1)=>S)
  rw [←e.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl;intro s _;rw [mul_sum];apply sum_congr rfl;intro a _
  have h : e (s,a)=Fin.cons s a := funext (fun _ => rfl)
  rw [h];simp [iid,Fin.prod_univ_succ,mul_assoc]

def lengthSum {B n : ℕ} (a : Fin n → Fin B) := ∑ i,((a i).val+1)

def L {B : ℕ} (p : Fin B → ℝ) (n : ℕ) := obsH (iid p n) lengthSum

private theorem L1 {B : ℕ} (p : Fin B → ℝ) : L p 1=entropy p := by
  have e := of_expectations (iid p 1) p lengthSum (fun s => s.val+1) (fun f => by
    rw [sum_cons];simp [iid,lengthSum,Fin.sum_univ_succ])
  exact e.trans (injective _ _ (by intro a b h;apply Fin.ext;exact Nat.add_right_cancel h))

private theorem L2 {B : ℕ} (p : Fin B → ℝ) : L p 2=entropy (push sumIndex (fun ij => p ij.1*p ij.2)) := by
  have e := of_expectations (iid p 2) (fun ij : Fin B × Fin B => p ij.1*p ij.2) lengthSum (fun ij => (sumIndex ij).val) (fun f => by
    rw [sum_cons,Fintype.sum_prod_type]
    apply sum_congr rfl;intro a _
    rw [sum_cons,mul_sum]
    apply sum_congr rfl;intro b _
    simp [iid,lengthSum,Fin.sum_univ_succ,sumIndex,mul_assoc,add_assoc])
  have i := same (fun ij : Fin B × Fin B => p ij.1*p ij.2) (fun ij => (sumIndex ij).val) sumIndex (fun _ _ => Fin.val_inj)
  exact e.trans (i.trans (agrees_finite ..))

private theorem L_mono {B : ℕ} (p : Fin B → ℝ) (pn : ∀ i,0≤p i) (pt : ∑ i,p i=1) (n : ℕ) : L p n ≤ L p (n+1) := by
  let T (xy : Fin B × (Fin n→Fin B)) := xy.1.val+1+lengthSum xy.2
  have eq := of_expectations (iid p (n+1)) (fun xy : Fin B × (Fin n→Fin B) => p xy.1*iid p n xy.2) lengthSum T (fun f => by
    rw [sum_cons,Fintype.sum_prod_type];simp [T,mul_sum,lengthSum,Fin.sum_univ_succ,mul_assoc])
  change _ ≤ obsH _ _
  rw [eq]
  have h := conditioning p (iid p n) T pn pt (nonneg p pn n)
  have e (x : Fin B) : obsH (iid p n) (fun y => T (x,y)) = L p n := same _ _ _ (fun y z => by simp [T])
  simpa only [e,←sum_mul,pt,one_mul] using h

theorem levels {B : ℕ} (z : Fin (B+1)→ℝ) (zn : ∀ i,0≤z i) (zt : ∑ i,z i=1) (q : z 0<1) :
    L (positiveLaw z) 1=H1 z ∧ L (positiveLaw z) 2=H2 z ∧ Monotone (L (positiveLaw z)) :=
  ⟨L1 _,L2 _,monotone_nat_of_le_succ (L_mono _ (positiveLaw_nn z zn q) (positiveLaw_total z zt q))⟩

/-- The nonempty lengths on the surviving raw runs are read in this order. -/
def emit {B : ℕ} : List Bool → List (Fin B) → List Bool
  | b::c,s::t => List.replicate (s.val+1) b ++ emit c t
  | _,_ => []

def out {B : ℕ} (c : List Bool) (a : Fin c.length → Fin B) := emit c (List.ofFn a)

def E {B : ℕ} (p : Fin B→ℝ) (c : List Bool) := obsH (iid p c.length) (out c)

/-- The rightward local credit is assigned at the last and penultimate
nonempty positions of each monochrome run of segment colors. -/
def credit (h₁ h₂ : ℝ) (b : Bool) : List Bool → ℝ
  | [] => h₁
  | c::tail => if c=b then (if tail.head?=some b then 0 else h₂-h₁) else h₁

def score (h₁ h₂ : ℝ) : List Bool → ℝ
  | [] => 0
  | b::tail => credit h₁ h₂ b tail + score h₁ h₂ tail

private theorem credit_edge (h₁ h₂ : ℝ) (b : Bool) (c : List Bool) (edge : c.head? ≠ some b) :
    credit h₁ h₂ b c=h₁ := by cases c with
    | nil => rfl
    | cons t c => simpa [credit] using (show (if t=b then (if c.head?=some b then 0 else h₂-h₁) else h₁)=h₁ by
        rw [if_neg (by simpa using edge)])

private theorem score_group (h₁ h₂ : ℝ) (b : Bool) (n : ℕ) (c : List Bool) (edge : c.head? ≠ some b) :
    score h₁ h₂ (List.replicate (n+1) b++c)=(if n=0 then h₁ else h₂)+score h₁ h₂ c := by
  induction n with
  | zero => simp [score,credit_edge _ _ _ _ edge]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,score,ih]
    cases n with
    | zero => simp [credit,edge];ring
    | succ n => simp [List.replicate_succ,credit]

private theorem emit_append {B : ℕ} (c d : List Bool) (a v : List (Fin B)) (h : a.length=c.length) :
    emit (c++d) (a++v) = emit c a ++ emit d v := by
  induction c generalizing a with
  | nil => cases a <;> simp_all [emit]
  | cons b c ih => cases a with
    | nil => simp at h
    | cons x a => simp [emit,ih a (by simpa using h),List.append_assoc]

private theorem emit_repeat {B : ℕ} (b : Bool) (v : List (Fin B)) :
    emit (List.replicate v.length b) v=List.replicate ((v.map (fun x => x.val+1)).sum) b := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [List.length_cons,List.replicate_succ,emit,ih,List.replicate_append_replicate]
    rfl

def draw {S : Type} [Fintype S] (p : S→ℝ) (n : ℕ) (f : List S→ℝ) := ∑ x,iid p n x*f (List.ofFn x)

private theorem draw_append {S : Type} [Fintype S] (p : S→ℝ) (n m : ℕ) (f : List S→ℝ) :
    draw p (n+m) f= ∑ x : Fin n→S, ∑ y : Fin m→S, iid p n x*iid p m y * f (List.ofFn x++List.ofFn y) := by
  let e := Fin.appendEquiv n m (α:=S)
  unfold draw
  rw [←e.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl;intro x _; apply sum_congr rfl;intro y _
  change iid p (n+m) (Fin.append x y)*f (List.ofFn (Fin.append x y)) = _
  rw [List.ofFn_fin_append,iid,Fin.prod_univ_add]
  simp [iid,Fin.append_left,Fin.append_right]

private theorem head_out {B : ℕ} (c : List Bool) (x : Fin c.length→Fin B) : (out c x).head?=c.head? := by
  cases c with
  | nil => rfl
  | cons b c => simp [out,List.ofFn_succ,emit,List.replicate_succ]

private theorem initial_length (b : Bool) (n : ℕ) (t : List Bool) (edge : t.head? ≠ some b) :
    ((List.replicate n b++t).takeWhile (· == b)).length = n := by
  have stop : t.takeWhile (· == b) = [] := by
    cases t with
    | nil => rfl
    | cons a t =>
      have ne : a ≠ b := by simpa using edge
      exact List.takeWhile_cons_of_neg (by simpa using ne : ¬(a == b) = true)
  rw [List.takeWhile_append_of_pos (fun a ha => by simp [List.eq_of_mem_replicate ha]),stop,List.append_nil,List.length_replicate]

private theorem repeated {B : ℕ} (b : Bool) (n : ℕ) (a : Fin n→Fin B) :
    emit (List.replicate n b) (List.ofFn a)=List.replicate (lengthSum a) b := by
  simpa only [List.length_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_apply,lengthSum] using emit_repeat b (List.ofFn a)

private theorem group {B : ℕ} (p : Fin B→ℝ) (pt : ∑ i,p i=1) (b : Bool) (n : ℕ) (c : List Bool)
    (edge : c.head?≠some b) : E p (List.replicate n b++c) = L p n + E p c := by
  let T (xy : (Fin n→Fin B) × (Fin c.length→Fin B)) := List.replicate (lengthSum xy.1) b ++ out c xy.2
  have exp := of_expectations (iid p (List.replicate n b++c).length)
    (fun xy : (Fin n→Fin B) × (Fin c.length→Fin B) => iid p n xy.1*iid p c.length xy.2)
    (out (List.replicate n b++c)) T (fun h => by
      change draw p (List.replicate n b++c).length (fun v => h (emit (List.replicate n b++c) v)) = _
      rw [List.length_append,List.length_replicate,draw_append,Fintype.sum_prod_type]
      apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
      rw [emit_append (List.replicate n b) c _ _ (by simp),repeated];rfl)
  apply exp.trans
  apply product _ _ (total p pt n) (total p pt c.length)
  intro x y
  constructor
  · intro eq
    have lens := congrArg (fun w : List Bool => (w.takeWhile (· == b)).length) eq
    have off (z : Fin c.length→Fin B) : (out c z).head? ≠ some b := by rw [head_out];exact edge
    change ((List.replicate _ b ++ out c x.2).takeWhile _).length = ((List.replicate _ b++out c y.2).takeWhile _).length at lens
    rw [initial_length b _ _ (off _),initial_length b _ _ (off _)] at lens
    change List.replicate _ b++out c x.2 = List.replicate _ b++out c y.2 at eq
    rw [lens] at eq
    exact ⟨lens,List.append_cancel_left eq⟩
  · rintro ⟨h₁,h₂⟩;change List.replicate _ b++_=List.replicate _ b++_;rw [h₁,h₂]

private theorem split_run (b : Bool) (c : List Bool) :
    ∃ n d, b::c=List.replicate (n+1) b++d ∧ d.head?≠some b := by
  induction c with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons a c ih =>
    by_cases h : a=b
    · subst a;obtain ⟨n,d,e,h⟩ := ih
      exact ⟨n+1,d,by rw [List.replicate_succ (n:=n+1),List.cons_append,e],h⟩
    · exact ⟨0,a::c,rfl,by simpa using h⟩

/-- For a fixed list of nonempty segment colors, the ordinary unmarked
word reveals each monochrome run's *total* surviving length. A single
positive segment contributes H1, two or more contribute at least H2. -/
theorem lower {B : ℕ} (z : Fin (B+1)→ℝ) (zn : ∀ i,0≤z i) (zt : ∑ i,z i=1) (q : z 0<1) (c : List Bool) :
    score (H1 z) (H2 z) c ≤ E (positiveLaw z) c := by
  obtain ⟨h₁,h₂,mono⟩ := levels z zn zt q
  cases c with
  | nil => simp [score,E,out,emit,obsH,iid,fiber,push]
  | cons b c =>
    obtain ⟨n,d,eq,edge⟩ := split_run b c
    have short : d.length < (b::c).length := by rw [eq];simp
    have ih := lower z zn zt q d
    rw [eq,score_group _ _ b n d edge,group _ (positiveLaw_total z zt q) b (n+1) d edge]
    apply add_le_add _ ih
    by_cases e : n=0
    · simp [e,h₁]
    · simpa only [if_neg e,←h₂] using mono (show 2≤n+1 by omega)
termination_by c.length
decreasing_by simp_all

end
end BDC.PositiveRunGroups
