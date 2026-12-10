module

public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! Proposed clean contract for the exact reference-spectrum selector.
The pairwise Euclidean-gap baseline is deliberately separate from the paper's
accelerated O(n log n) nearest-l1 routine. Tables alpha/beta are ordinary input
words at this component boundary; the final reference caller must construct
them by executing the checked candidate-statistics producer. -/
noncomputable section
namespace NLAIndividualReferenceSelector
open DeterministicSpectralRegularisation NLAPolynomialDegree
open scoped Classical

def firstOther (i : ℕ) : ℕ := if i = 0 then 1 else 0

def distanceSq (memory : ℕ → ℝ) (nodes i j : ℕ) : ℝ :=
  Complex.normSq (readComplex memory nodes i - readComplex memory nodes j)

def gapSq (n : ℕ) (memory : ℕ → ℝ) (nodes i : ℕ) : ℝ :=
  (List.range n).foldl
    (fun best j => if j = i then best else min best (distanceSq memory nodes i j))
    (distanceSq memory nodes i (firstOther i))

def score (initial : MachineState) (i : ℕ) : ℝ :=
  let g := gapSq (initial.indices 0) initial.memory (initial.indices 114001) i
  if g = 0 then 0 else
    initial.memory (initial.indices 114002 + 2*i) *
      initial.memory (initial.indices 114003 + 2*i) / g

def ratioSq (initial : MachineState) (i : ℕ) : ℝ :=
  initial.registers 114000 ^ 2 * score initial i /
    ((2 : ℝ)^32 * (initial.indices 0 : ℝ)^2)

def active (initial : MachineState) (i : ℕ) : Prop :=
  (2 : ℝ)^40 * (initial.indices 0 : ℝ)^2 <
    initial.registers 114000 ^ 2 * score initial i

def upperExponent (a : ℝ) : ℕ :=
  if h : ∃ k : ℕ, a < (4 : ℝ)^k then Nat.find h else 0

def weight (initial : MachineState) (i : ℕ) : ℕ :=
  if active initial i then upperExponent (ratioSq initial i) - 1 else 0

def totalWeight (initial : MachineState) : ℕ :=
  ((List.range (initial.indices 0)).map (weight initial)).sum

def badCount (initial : MachineState) : ℕ :=
  ((List.range (initial.indices 0)).filter
    (fun i => decide (initial.registers 114001 ^ 2 < score initial i))).length

def maxRatio (initial : MachineState) : ℝ :=
  (List.range (initial.indices 0)).foldl (fun a i => max a (ratioSq initial i)) 1

def depth (initial : MachineState) : ℕ :=
  Nat.clog 2 (upperExponent (maxRatio initial))


end NLAIndividualReferenceSelector
end
