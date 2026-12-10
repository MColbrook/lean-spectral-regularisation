module

public import SpectralRegularisation.Implementation.LocalIterationRectangularPaddingDataWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentGramWork
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

@[expose] public section

/-! Literal definitions from the independently AI-reviewed numerator interface. The 119xxx
bank is private to the numerator data. Mathlib Gram-Schmidt retains the Apache2.0 authors'
original credit. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorFactorization
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationRectangularReferencePadding
open NLALocalIterationMixedMomentContraction
open scoped BigOperators

def columnSpace {d r : ℕ} (A : Matrix (Fin d) (Fin r) ℂ) :
    Submodule ℂ (Fin d → ℂ) :=
  Submodule.span ℂ (Set.range (fun j : Fin r => fun i : Fin d => A i j))

def columnRank {d r : ℕ} (A : Matrix (Fin d) (Fin r) ℂ) : ℕ :=
  Module.finrank ℂ (columnSpace A)

def columnSquare {d r : ℕ} (A : Matrix (Fin d) (Fin r) ℂ) (j : Fin r) : ℝ :=
  ∑ i, Complex.normSq (A i j)

def columnPairing {d r : ℕ} (A : Matrix (Fin d) (Fin r) ℂ) (j k : Fin r) : ℂ :=
  ∑ i, star (A i j)*A i k

def matApply {d r : ℕ} (A : Matrix (Fin d) (Fin r) ℂ) (c : Fin r → ℂ) : Fin d → ℂ :=
  fun i => ∑ j, A i j*c j

def factorEnd (s : MachineState) : ℕ :=
  s.indices 31+12*(s.indices 0*s.indices 1)+12*(s.indices 1*s.indices 1)+
    20*s.indices 0+16*s.indices 1+128

def transformedCoefficient (initial : MachineState)
    (t : Fin (initial.indices 0)) (j : Fin (initial.indices 2)) : ℂ :=
  ∑ k : Fin (initial.indices 1),
    readComplex initial.memory (initial.indices 15) (j.val*initial.indices 1+k.val)*
    readComplex initial.memory (initial.indices 16) (t.val*initial.indices 1+k.val)

end NLALocalIterationLowNumeratorFactorization
end
