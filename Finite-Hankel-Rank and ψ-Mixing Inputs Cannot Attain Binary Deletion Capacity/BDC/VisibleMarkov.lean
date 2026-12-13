import BDC.Decoding
import BDC.BlockLimit
import BDC.TwoSided

/-! Finite-order Markov approximation on the visible binary alphabet. The
next-symbol transition is taken from the original law on a context and its
one-bit extension. All finite-path and information statements below concern
these same word probabilities. -/
namespace BDC.VisibleMarkov
open BDC.Cylinders BDC.Source BDC.Information BDC.PathLaw BDC.ConditionalRank MeasureTheory Set
open scoped BigOperators
noncomputable section

/-- The suffix actually available, including a history shorter than `k`. -/
def suffix (k : ℕ) (u : Word) : Word := u.drop (u.length-k)

def kernel (P : Family) (k : ℕ) (u : Word) (b : Bool) : ℝ :=
  mass P (suffix k u ++ [b])/mass P (suffix k u)

private def revMass (P : Family) (k : ℕ) : Word → ℝ
  | [] => 1
  | b::u => revMass P k u * kernel P k u.reverse b

private def value (P : Family) (k : ℕ) (u : Word) := revMass P k u.reverse

private theorem val_snoc (P : Family) (k : ℕ) (u : Word) (b : Bool) :
    value P k (u++[b]) = value P k u * kernel P k u b := by simp [value,revMass]

theorem kernel_pos (P : Family) (pos : ∀ u, 0<mass P u) (k : ℕ) (u : Word) (b : Bool) :
    0 < kernel P k u b := div_pos (pos _) (pos _)

private theorem kernel_total (P : Family) (st : Stationary P) (pos : ∀ u, 0<mass P u) (k : ℕ) (u : Word) :
    kernel P k u false + kernel P k u true = 1 := by
  rw [kernel,kernel,←add_div,←st.2.2,div_self (pos _).ne']

private theorem val_bounds (P : Family) (st : Stationary P) (pos : ∀ u, 0<mass P u) (k : ℕ) (u : Word) :
    0<value P k u ∧ value P k u ≤ 1 := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨zero_lt_one,le_rfl⟩
  | append_singleton u b ih =>
    have hb := kernel_pos P pos k u b
    have e := kernel_total P st pos k u
    have top : kernel P k u b ≤ 1 := by cases b <;> linarith [kernel_pos P pos k u false,kernel_pos P pos k u true]
    rw [val_snoc]
    exact ⟨mul_pos ih.1 hb,(mul_le_of_le_one_right ih.1.le top).trans ih.2⟩

def source (P : Family) (k : ℕ) (st : Stationary P) (pos : ∀ u,0<mass P u) : Family :=
  fun u => ⟨value P k u,(val_bounds P st pos k u).1.le,(val_bounds P st pos k u).2⟩

variable {P : Family} (st : Stationary P) (pos : ∀ u, 0<mass P u) (k : ℕ)
local notation "Q" => source P k st pos

theorem positive (u : Word) : 0 < mass Q u := (val_bounds P st pos k u).1

theorem snoc (u : Word) (b : Bool) : mass Q (u++[b]) = mass Q u * kernel P k u b := val_snoc P k u b

private theorem suffix_short (u : Word) (h : u.length ≤ k) : suffix k u = u := by simp [suffix,Nat.sub_eq_zero_of_le h]

private theorem suffix_append {u v : Word} (h : k≤v.length) : suffix k (u++v) = suffix k v := by
  unfold suffix
  rw [List.length_append, List.drop_append]
  have big : u.length ≤ u.length+v.length-k := by omega
  rw [List.drop_eq_nil_of_le big,List.nil_append]
  congr 1
  omega

theorem agrees (u : Word) (h : u.length≤k+1) : mass Q u = mass P u := by
  induction u using List.reverseRecOn with
  | nil => exact st.1.symm
  | append_singleton u b ih =>
    have short : u.length≤k := by simp at h;omega
    rw [snoc,ih (by omega),kernel,suffix_short k u short]
    field_simp [(pos u).ne']

theorem stationary : Stationary Q := by
  refine ⟨rfl,?_,?_⟩
  · intro w
    induction w using List.reverseRecOn with
    | nil => rw [agrees st pos k [] (by simp),agrees st pos k [false] (by simp),agrees st pos k [true] (by simp)];exact st.2.1 []
    | append_singleton w b ih =>
      by_cases short : w.length<k
      · have match1 (a : Bool) : mass Q (a::(w++[b]))=mass P (a::(w++[b])) := agrees st pos k _ (by simp;omega)
        rw [agrees st pos k _ (by simp;omega),match1,match1]
        exact st.2.1 _
      · have eq (a : Bool) : kernel P k (a::w) b = kernel P k w b := by
          change mass P (suffix k ([a]++w)++[b])/mass P (suffix k ([a]++w)) = _
          rw [suffix_append k (by omega)];rfl
        change mass Q (w++[b]) = mass Q ((false::w)++[b])+mass Q ((true::w)++[b])
        simp only [snoc,eq,←add_mul,←ih]
  · intro w
    rw [snoc,snoc,←mul_add,kernel_total P st pos,mul_one]

/-- Every length-`k+1` or shorter input marginal is preserved exactly. -/
theorem marginal_eq (n : ℕ) (hn : n≤k+1) : marginal Q n = marginal P n :=
  funext fun a => agrees st pos k (List.ofFn a) (by simpa using hn)

/-- The probability, conditional on the visible starting context `u`, that
the terminal context after `n` input steps is `v`. -/
def contextTransition (A : Family) (k n : ℕ) (u v : Word) : ℝ :=
  ∑ z : Raw n, if suffix k (u++List.ofFn z)=v then mass A (u++List.ofFn z)/mass A u else 0

/-- A standard primitivity criterion for the actual context process:
every pair of states communicates at every length at least the memory. In
particular each state admits return paths at two consecutive positive times. -/
theorem primitive (n : ℕ) (hn : k≤n) (u v : Word) (hv : v.length=k) :
    0 < contextTransition Q k n u v := by
  let w := List.replicate (n-k) false ++ v
  have hw : w.length=n := by simp [w,hv];omega
  let z : Raw n := fun i => w.get ⟨i.val,hw.symm ▸ i.isLt⟩
  have ez : List.ofFn z=w := by apply List.ext_getElem <;> simp [z,hw]
  have good : suffix k (u++List.ofFn z)=v := by
    rw [ez];change suffix k (u++(List.replicate _ false++v))=v
    rw [←List.append_assoc,suffix_append k (by omega),suffix_short k v hv.le]
  let F (a : Raw n) := if suffix k (u++List.ofFn a)=v then mass Q (u++List.ofFn a)/mass Q u else 0
  have nz : 0<F z := by simp only [F,good,if_true];exact div_pos (positive st pos k _) (positive st pos k _)
  exact nz.trans_le (Finset.single_le_sum (f:=F) (fun a _ => by dsimp [F];split;exact div_nonneg (positive st pos k _).le (positive st pos k _).le;exact le_rfl) (Finset.mem_univ z))

/-- The ordinary order-`k` Markov property is stated on genuine path
probabilities for every finite observed history, with the stationary path
law and all of its finite marginals included. -/
theorem path_markov : ∃ μ : ProbabilityMeasure Path, (∀ n, Matches Q n μ) ∧
    MeasurePreserving shift (μ:Measure Path) μ ∧ ∀ (u : Word) (b : Bool),
      (μ:Measure Path).real (BDC.InvariantRank.wordAtom (u++[b])) /
        (μ:Measure Path).real (BDC.InvariantRank.wordAtom u) = kernel P k u b := by
  obtain ⟨μ,hm⟩ := exists_path_law Q (stationary st pos k)
  refine ⟨μ,hm,measurePreserving_shift Q (stationary st pos k) μ hm,?_⟩
  have word (u : Word) : (μ:Measure Path).real (BDC.InvariantRank.wordAtom u) = mass Q u := by
    simpa only [←BDC.InvariantRank.wordAtom_ofFn,List.ofFn_get,marginal] using hm u.length u.get
  intro u b
  rw [word,word,snoc]
  field_simp [(positive st pos k u).ne']

private def xlog (A R : Family) (n : ℕ) := ∑ a, marginal A n a * Real.log (marginal R n a)
private def incr (A P : Family) (k n : ℕ) := ∑ b : Bool, ∑ a : Raw n,
  mass A (List.ofFn a ++ [b]) * Real.log (kernel P k (List.ofFn a) b)

private theorem xlog_step (A : Family) (sta : Stationary A) (n : ℕ) :
    xlog A Q (n+1) = xlog A Q n + incr A P k n := by
  let e := Fin.snocEquiv (fun _ : Fin (n+1) => Bool)
  rw [xlog,←e.sum_comp]
  simp only [Fintype.sum_prod_type,e,Fin.snocEquiv_apply,marginal,List.ofFn_succ',Fin.snoc_last,
    Fin.snoc_castSucc,List.concat_eq_append,snoc,Real.log_mul (positive st pos k _).ne' (kernel_pos P pos k _ _).ne',
    mul_add,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [←Finset.sum_mul,Fintype.sum_bool,add_comm,←sta.2.2]
    rfl

private theorem incr_stable (A : Family) (sta : Stationary A) (t : ℕ) :
    incr A P k (t+k) = incr A P k k := by
  unfold incr
  apply Finset.sum_congr rfl
  intro b _
  let e := Fin.appendEquiv t k (α := Bool)
  rw [←e.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  change ∑ z : Raw t, mass A (List.ofFn (Fin.append z a)++[b]) * Real.log (kernel P k (List.ofFn (Fin.append z a)) b) = _
  simp only [List.ofFn_fin_append,List.append_assoc,kernel,suffix_append k (by simp : k≤(List.ofFn a).length),←Finset.sum_mul,BDC.Rate.sum_prefix A sta]

private theorem incr_eq (n : ℕ) : incr P P k n = incr Q P k n := by
  have short (t : ℕ) (ht : t≤k) : incr P P k t = incr Q P k t := by
    unfold incr
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    rw [agrees st pos k _ (by simp;omega)]
  by_cases hn : n≤k
  · exact short n hn
  · have eq : n=n-k+k := by omega
    calc
      _ = incr P P k k := by
        conv_lhs => rw [eq]
        exact incr_stable k P st _
      _ = incr Q P k k := short k le_rfl
      _ = incr Q P k n := by
        conv_rhs => rw [eq]
        exact (incr_stable k Q (stationary st pos k) _).symm

private theorem cross_eq (n : ℕ) : xlog P Q n = xlog Q Q n := by
  induction n with
  | zero => rw [xlog,xlog,marginal_eq st pos k 0 (by omega)]
  | succ n ih => rw [xlog_step st pos k P st,xlog_step st pos k Q (stationary st pos k),ih,incr_eq st pos k]

theorem entropy_max (n : ℕ) :
    BDC.RowSplit.entropy (marginal P n) ≤ BDC.RowSplit.entropy (marginal Q n) := by
  have g := BDC.Decoding.gibbs_sub (marginal P n) (marginal Q n) (marginal_nonneg P n)
    (marginal_nonneg Q n) (marginal_total P st n) (marginal_total Q (stationary st pos k) n).le
    (fun a _ => positive st pos k _)
  change 0 ≤ ∑ a, marginal P n a * (Real.log (marginal P n a) - Real.log (marginal Q n a)) at g
  simp only [mul_sub,Finset.sum_sub_distrib] at g
  have e := cross_eq st pos k n
  unfold xlog at e
  rw [e] at g
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  simp only [Real.negMulLog,neg_mul,Finset.sum_neg_distrib]
  linarith

/-- A positive, irreducible, aperiodic order-`k` law on the *visible* bits.
All sufficiently long transition lengths have strictly positive probability
between every pair of actual `k`-symbol contexts. -/
def PrimitiveMarkov (k : ℕ) (R : Family) : Prop := Stationary R ∧
  (∀ w,0<mass R w) ∧
  (∀ u b, mass R (u++[b])/mass R u = mass R (suffix k u++[b])/mass R (suffix k u)) ∧
  ∀ n ≥ k, ∀ u v : Word, u.length=k → v.length=k → 0<contextTransition R k n u v

theorem realizes : PrimitiveMarkov k Q := by
  refine ⟨stationary st pos k,positive st pos k,?_,fun n hn u v _ hv => primitive st pos k n hn u v hv⟩
  intro u b
  have short : (suffix k u).length≤k := by simp [suffix];omega
  rw [snoc,agrees st pos k (suffix k u++[b]) (by simp;omega),agrees st pos k (suffix k u) (by omega)]
  unfold kernel
  field_simp [(positive st pos k u).ne']

private theorem suffix_reduced (u v : Word) : suffix k (suffix k u ++ v) = suffix k (u++v) := by
  have rev (a : Word) : suffix k a = (a.reverse.take k).reverse := by simp [suffix,List.take_reverse]
  rw [rev,rev (u++v),List.reverse_append,List.reverse_append,rev u,List.reverse_reverse,
    List.take_append,List.take_append,List.take_take,Nat.min_eq_left (Nat.sub_le ..)]

private theorem continuation {a b : Word} (h : suffix k a=suffix k b) (t : Word) :
    mass Q (a++t)*mass Q b=mass Q (b++t)*mass Q a := by
  induction t using List.reverseRecOn with
  | nil => simp [mul_comm]
  | append_singleton t z ih =>
    have e : kernel P k (a++t) z=kernel P k (b++t) z := by
      simp only [kernel,←suffix_reduced k a t,h,suffix_reduced]
    rw [←List.append_assoc,←List.append_assoc,snoc,snoc,e,mul_right_comm _ _ (mass Q b),ih,mul_right_comm]

private def relative (R : Family) (u v : Word) := mass R (u++v)/(mass R u*mass R v)

private theorem reduce_left (u v : Word) : relative Q u v = relative Q (suffix k u) v := by
  have e : suffix k u = suffix k (suffix k u) := by apply Eq.symm;apply suffix_short;simp [suffix];omega
  have h := continuation st pos k e v
  unfold relative
  field_simp [(positive st pos k _).ne']
  linear_combination h

private theorem reduce_right (u v : Word) : relative Q u v = relative Q u (v.take k) := by
  by_cases h : v.length≤k
  · rw [List.take_of_length_le h]
  let t := v.take k
  let r := v.drop k
  have tk : t.length=k := by simp [t,Nat.min_eq_left (by omega : k≤v.length)]
  have split : t++r = v := List.take_append_drop k v
  have eq := continuation st pos k (suffix_append k (u:=u) (v:=t) tk.ge) r
  rw [List.append_assoc,split] at eq
  change relative Q u v = relative Q u t
  unfold relative
  field_simp [(positive st pos k _).ne']
  linear_combination eq

/-- A single product comparison, with no separating gap required. This
includes arbitrarily long pasts and futures even when the smallest allowed
transition is very small. -/
theorem comparison : ∃ c C : ℝ, 0<c ∧ 0<C ∧ ProductBounds Q 0 c C := by
  classical
  let B := BDC.Subadditivity.Out k
  let W := BDC.Subadditivity.word k
  let : Nonempty B := ⟨BDC.Subadditivity.encode k []⟩
  let R (p : B×B) := relative Q (W p.1) (W p.2)
  obtain ⟨m,hm⟩ := Finite.exists_min R
  obtain ⟨M,hM⟩ := Finite.exists_max R
  have pp (p : B×B) : 0<R p := div_pos (positive st pos k _) (mul_pos (positive st pos k _) (positive st pos k _))
  have atom (u v : Word) : R m*mass Q u*mass Q v ≤ mass Q (u++v) ∧ mass Q (u++v) ≤ R M*mass Q u*mass Q v := by
    let a := BDC.Subadditivity.encode k (suffix k u)
    let b := BDC.Subadditivity.encode k (v.take k)
    have ha : W a=suffix k u := BDC.Subadditivity.word_encode _ _ (by simp [suffix];omega)
    have hb : W b=v.take k := BDC.Subadditivity.word_encode _ _ (by simp)
    have eq : relative Q u v = R (a,b) := by
      rw [reduce_left st pos k u v,reduce_right st pos k (suffix k u) v]
      change _=relative Q (W a) (W b)
      rw [ha,hb]
    have low := hm (a,b)
    have up := hM (a,b)
    rw [←eq] at low up
    have hpos := mul_pos (positive st pos k u) (positive st pos k v)
    exact ⟨by simpa only [mul_assoc] using (le_div_iff₀ hpos).mp low,
      by simpa only [mul_assoc] using (div_le_iff₀ hpos).mp up⟩
  refine ⟨R m,R M,pp m,pp M,fun j _ u v => ?_⟩
  have sum (t : ℝ) : ∑ z : Raw j,t*mass Q (u++List.ofFn z)*mass Q v = t*mass Q u*mass Q v := by
    rw [←Finset.sum_mul,←Finset.mul_sum,BDC.Rate.sum_suffix Q (stationary st pos k)]
  constructor
  · rw [←sum];exact Finset.sum_le_sum fun z _ => (atom (u++List.ofFn z) v).1
  · rw [←sum];exact Finset.sum_le_sum fun z _ => (atom (u++List.ofFn z) v).2

/-- Beyond the memory length, every next symbol has exactly the same
conditional entropy. The slope is the given raw `(k+1)`-block conditional
entropy, in bits. -/
theorem entropy_tail (j : ℕ) : BDC.RowSplit.entropy (marginal Q (k+j)) =
    BDC.RowSplit.entropy (marginal P k) + j*(BDC.RowSplit.entropy (marginal P (k+1)) - BDC.RowSplit.entropy (marginal P k)) := by
  let H (n : ℕ) := BDC.RowSplit.entropy (marginal Q n)
  have realH (n : ℕ) : H n= -xlog Q Q n / Real.log 2 := by simp [H,BDC.RowSplit.entropy,Real.negMulLog,xlog]
  have incrEq (t : ℕ) : H (k+t+1)-H (k+t) = H (k+1)-H k := by
    simp only [realH,xlog_step st pos k Q (stationary st pos k)]
    have e : incr Q P k (k+t) = incr Q P k k := by rw [Nat.add_comm];exact incr_stable k Q (stationary st pos k) t
    rw [e];ring
  have tail : H (k+j) = H k+j*(H (k+1)-H k) := by
    induction j with
    | zero => simp
    | succ j ih => have e := incrEq j;push_cast;change H (k+j+1)=_;linarith
  have h0 := marginal_eq st pos k k (by omega)
  have h1 := marginal_eq st pos k (k+1) le_rfl
  simpa only [H,h0,h1] using tail

/-- The probability of an entire future depends on the past through its
last `k` visible bits. The scalar is the ratio of the two past masses. -/
theorem prediction (u v : Word) : mass Q (u++v) =
    (mass Q u / mass Q (suffix k u)) * mass Q (suffix k u++v) := by
  have idem : suffix k u = suffix k (suffix k u) := by symm;apply suffix_short;simp [suffix];omega
  have eq := continuation st pos k idem v
  field_simp [(positive st pos k _).ne']
  linear_combination eq

/-- Markovizing a visible order-`k` law reconstructs every word probability. -/
theorem PrimitiveMarkov.reconstruct {R : Family} {k : ℕ} (h : PrimitiveMarkov k R) :
    source R k h.1 h.2.1=R := by
  funext u
  apply Subtype.ext
  change mass _ u=mass R u
  induction u using List.reverseRecOn with
  | nil => exact h.1.1.symm
  | append_singleton u b ih =>
    rw [snoc,ih]
    have e := h.2.2.1 u b
    change mass R (u++[b])/mass R u = kernel R k u b at e
    rw [←e]
    field_simp [(h.2.1 u).ne']

end
end BDC.VisibleMarkov
