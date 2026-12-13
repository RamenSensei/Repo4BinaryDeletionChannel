import BDC.EntropyIntervals
import Mathlib.Data.Rat.Floor
import BDC.Source

/-! A rational interval certificate for a six-point distribution of raw run
parameters. All finite tails in the certificate are bounded in the analytic
proof, independently of these arithmetic computations. -/
namespace BDC.RunWitnessData
open Finset BDC.EntropyIntervals

def six (f : Fin 6 → ℚ) : ℚ := f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5))))

def qsum : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 0
  | n+1, f => qsum n f + f n

theorem six_eq (f : Fin 6 → ℚ) : six f = ∑ i, f i := by
  simp [six,Fin.sum_univ_succ]

theorem qsum_eq (n : ℕ) (f : ℕ → ℚ) : qsum n f = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [qsum]
  | succ n ih => rw [qsum,ih,sum_range_succ]

def cutoff : ℕ := 96
def slope : Fin 6 → ℕ := ![5, 14, 26, 41, 63, 92]
def count : Fin 6 → ℕ := ![5367, 2604, 1237, 558, 191, 43]
def weight (i : Fin 6) : ℚ := count i / 10000
def grid : ℕ := 1000000000000

def down (x : ℚ) : ℚ := (⌊x*grid⌋:ℚ)/grid
def up (x : ℚ) : ℚ := (⌈x*grid⌉:ℚ)/grid

def zeroMass (i : Fin 6) : ℚ := 1/(2:ℚ)^slope i
def empty : ℚ := six fun i => weight i * zeroMass i

def poissonLo (i : Fin 6) (k : ℕ) : ℚ :=
  down (zeroMass i * (slope i * l2)^k / k.factorial)
def poissonHi (i : Fin 6) (k : ℕ) : ℚ :=
  up (zeroMass i * (slope i * u2)^k / k.factorial)

def psLo (k : ℕ) : ℚ := if k=0 then 0 else
  down ((six fun i => weight i*poissonLo i k)/(1-empty))
def psHi (k : ℕ) : ℚ := if k=0 then 0 else
  up ((six fun i => weight i*poissonHi i k)/(1-empty))

def sumLo (k : ℕ) : ℚ := qsum (k+1) fun j => psLo j*psLo (k-j)
def sumHi (k : ℕ) : ℚ := qsum (k+1) fun j => psHi j*psHi (k-j)

def hLower (l u : ℚ) := down (low l u)
def hUpper (l u : ℚ) := up (high l u)

def single : ℚ := qsum cutoff fun k => hLower (psLo k) (psHi k)
def double : ℚ := qsum cutoff fun k => hLower (sumLo k) (sumHi k)
def upperNat (i : Fin 6) : ℚ :=
  (qsum cutoff fun k => hUpper (poissonLo i k) (poissonHi i k)) +
  u2*(slope i*u2+1-qsum cutoff fun k => (k+1:ℚ)*poissonLo i k) + (1/2:ℚ)^cutoff

def averageUpper : ℚ := six fun i => weight i*upperNat i
def meanSlope : ℚ := six fun i => weight i*slope i
def start : ℚ := (1-empty)^2*(1+empty^2)
def join : ℚ := empty*(1-empty)*(1+empty^2)

theorem weight_total : ∑ i,weight i = 1 := by rw [←six_eq]; decide +kernel
theorem weight_nonnegative (i) : 0 ≤ weight i := by unfold weight;positivity
theorem slope_pos (i) : 0<slope i := by fin_cases i <;> decide
theorem empty_bounds : 0≤empty ∧ empty<1 := by decide +kernel
theorem join_bounds : 0≤join ∧ join≤1 := by decide +kernel
theorem start_nonneg : 0≤start := by decide +kernel

end BDC.RunWitnessData
