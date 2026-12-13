import BDC.RetainedBounds
import BDC.PeriodicRow

/- At d = 0 the phase trace follows the
original orbit deterministically. Reading from that raw law at d gives
exactly the finite-residue reference used in the paper. -/
namespace BDC.OrbitBridge
open BDC BDC.Cylinders BDC.PeriodicRow BDC.Thinning BDC.AntiConcentration
open scoped ENNReal
noncomputable section

theorem deterministic (V : Orbit) (s : ℕ) (b : Bool) (y : Word) :
    fixedTrace V 0 s (b::y) = if V.bit s = b then fixedTrace V 0 (s+1) y else 0 := by
  rw [fixed_cons,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr V.hpos)]
  · simp [residueWeight,zero_pow V.hpos.ne']
  · intro j _ hj
    simp [residueWeight,zero_pow hj]

/-- At zero deletion the phase law is the point mass on the actual raw word. -/
theorem raw_indicator (V : Orbit) (s : ℕ) (y : Word) :
    fixedTrace V 0 s y = if PeriodicRow.raw V s y.length = y then 1 else 0 := by
  induction y generalizing s with
  | nil => simp [PeriodicRow.raw, fixed_empty V le_rfl zero_lt_one]
  | cons b y ih =>
    rw [deterministic, ih]
    by_cases h : V.bit s = b <;> simp [PeriodicRow.raw, h]

def phase (V : Orbit) (s : ℕ) (y : Word) : E := ENNReal.ofReal (fixedTrace V 0 s y)

theorem shifted (V : Orbit) (s : ℕ) : skip 1 (phase V s) = phase V (s+1) := by
  funext w
  rw [skip_one]
  cases h : V.bit s <;> simp [phase,deterministic,h]

theorem finite_read (V : Orbit) {d : ℝ} (hd1 : d < 1) (s : ℕ) (y : Word) :
    read (ENNReal.ofReal d) y (phase V s) ≠ ⊤ := by
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
  apply read_le_empty _ (ENNReal.ofReal_lt_one.mpr hd1) (phase V s)
  intro w
  unfold phase
  rw [← ENNReal.ofReal_add (fixed_nonneg V le_rfl zero_lt_one _ _)
      (fixed_nonneg V le_rfl zero_lt_one _ _),fixed_consistent V le_rfl zero_lt_one]

def R (V : Orbit) (d : ℝ) (s : ℕ) (y : Word) : ℝ :=
  (read (ENNReal.ofReal d) y (phase V s)).toReal

theorem step (V : Orbit) {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1)
    (s : ℕ) (b : Bool) (y : Word) :
    R V d s (b::y) = (if V.bit s = b then (1-d)*R V d (s+1) y else 0) +
      d * R V d (s+1) (b::y) := by
  unfold R
  rw [read_head,shifted]
  have lt1 := ENNReal.ofReal_lt_one.mpr hd1
  by_cases hb : V.bit s = b
  · have eq : (fun t => phase V s (b::t)) = phase V (s+1) := by
      funext t
      simp [phase,deterministic,hb]
    rw [eq, if_pos hb, ENNReal.toReal_add
      (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
        (finite_read V hd1 _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite_read V hd1 _ _))]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_sub_of_le lt1.le ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal hd]
  · have eq : (fun t => phase V s (b::t)) = fun t => (0:E)*phase V (s+1) t := by
      funext t
      simp [phase,deterministic,hb]
    rw [eq,read_smul]
    simp [hb,ENNReal.toReal_mul,ENNReal.toReal_ofReal hd]

theorem unroll (V : Orbit) {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1)
    (s : ℕ) (b : Bool) (y : Word) (n : ℕ) :
    R V d s (b::y) =
      (∑ j ∈ Finset.range n, if V.bit (s+j) = b then
        (1-d)*d^j * R V d (s+j+1) y else 0) + d^n * R V d (s+n) (b::y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih,step V hd hd1 (s+n) b y, Finset.sum_range_succ,pow_succ,show s+n.succ = s+n+1 by omega]
    split <;> ring

theorem agrees (V : Orbit) {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1)
    (s : ℕ) (y : Word) : R V d s y = fixedTrace V d s y := by
  induction y generalizing s with
  | nil => simp [R,Thinning.read,phase,fixed_empty V le_rfl zero_lt_one,fixed_empty V hd hd1]
  | cons b y ih =>
    have hp : R V d (s+V.h) (b::y) = R V d s (b::y) := by
      have hh : phase V (s+V.h) = phase V s := by
        funext w
        simp only [phase,fixed_periodic]
      rw [R,hh,R]
    have h := unroll V hd hd1 s b y V.h
    rw [hp] at h
    have kn : 1 - d^V.h ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hd hd1 V.hpos.ne')).ne'
    rw [fixed_cons]
    apply mul_right_cancel₀ kn
    rw [Finset.sum_mul]
    have eq : R V d s (b::y) * (1-d^V.h) =
        ∑ j ∈ Finset.range V.h, if V.bit (s+j) = b then
          (1-d)*d^j * R V d (s+j+1) y else 0 := by linarith only [h]
    rw [eq]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    split
    · unfold residueWeight
      field_simp
    · ring

theorem orbit_nonneg (V : Orbit) (y : Word) : 0 ≤ orbitTrace V 0 y :=
  div_nonneg (Finset.sum_nonneg fun s _ => fixed_nonneg V le_rfl zero_lt_one s y) (by positivity)

theorem orbit_le (V : Orbit) (y : Word) : orbitTrace V 0 y ≤ 1 := by
  induction y with
  | nil => exact (orbit_empty V le_rfl zero_lt_one).le
  | cons b w ih =>
    have e := orbit_stationary V le_rfl zero_lt_one w
    cases b
    · exact (le_add_of_nonneg_right (orbit_nonneg V (true::w))).trans (e.le.trans ih)
    · exact (le_add_of_nonneg_left (orbit_nonneg V (false::w))).trans (e.le.trans ih)

def uniformOrbit (V : Orbit) : Family :=
  fun y => ⟨orbitTrace V 0 y, orbit_nonneg V y, orbit_le V y⟩

/-- Explicit uniform average of deterministic raw phases, including the empty word. -/
theorem uniform_mass (V : Orbit) (y : Word) :
    mass (uniformOrbit V) y =
      (∑ s ∈ Finset.range V.h, if PeriodicRow.raw V s y.length = y then (1:ℝ) else 0) / V.h := by
  change orbitTrace V 0 y = _
  simp only [orbitTrace, raw_indicator]

theorem stationary (V : Orbit) : Stationary (uniformOrbit V) :=
  ⟨orbit_empty V le_rfl zero_lt_one,
    fun w => (orbit_stationary V le_rfl zero_lt_one w).symm,
    fun w => (orbit_consistent V le_rfl zero_lt_one w).symm⟩

theorem sum_read (V : Orbit) (δ : E) (y : Word) (n : ℕ) :
    read δ y (fun t => ∑ s ∈ Finset.range n, phase V s t) =
       ∑ s ∈ Finset.range n, read δ y (phase V s) := by
  induction n with
  | zero =>
    have hz := read_smul δ y 0 (phase V 0)
    simpa using hz
  | succ n ih =>
    simp only [Finset.sum_range_succ,read_add,ih]

theorem retained_orbit (V : Orbit) {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1) (y : Word) :
    Thinning.retained d (uniformOrbit V) y = orbitTrace V d y := by
  have hp : (0:ℝ) < V.h := Nat.cast_pos.mpr V.hpos
  have e : Thinning.raw (uniformOrbit V) =
      fun w => ENNReal.ofReal ((V.h : ℝ)⁻¹) * ∑ s ∈ Finset.range V.h, phase V s w := by
    funext w
    change ENNReal.ofReal (orbitTrace V 0 w) = _
    rw [orbitTrace,div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun s _ => fixed_nonneg V le_rfl zero_lt_one s w)]
    rfl
  rw [Thinning.retained,e,read_smul,sum_read,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum (fun s _ => finite_read V hd1 s y),orbitTrace,div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  exact agrees V hd hd1 s y

/-- The periodic atom estimate using exactly the stationary thinning from TIT. -/
theorem retained_atom (V : Orbit) {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (s n : ℕ) (hs : s < V.h) (y : Word) :
    Channel.row d (1-d) (PeriodicRow.raw V s n) y ≤
      ((V.h : ℝ)*(1-d^V.h) / ((1-d)*Real.sqrt (min (d^V.h) (1-d^V.h)))) *
      Thinning.retained d (uniformOrbit V) y / Real.sqrt (y.length+1 : ℝ) := by
  rw [retained_orbit V hd.le hd1]
  exact periodic_row_bound V hd hd1 s n hs y

end
end BDC.OrbitBridge
