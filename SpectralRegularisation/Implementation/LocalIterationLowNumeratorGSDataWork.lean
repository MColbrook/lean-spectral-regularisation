module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologSemanticsWork

@[expose] public section

/-! Internal exact Gram-Schmidt invariant, to be constructed from the
actual zero initializer and preserved by the executed original-column
body. The raw factor does not receive any of these facts as an input. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorGSData
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorLayout
open NLALocalIterationLowNumeratorFactorization

def sourceMatrix (original : MachineState) : Matrix (Fin (original.indices 0)) (Fin (original.indices 1)) ℂ :=
  fun i j=>readComplex original.memory (original.indices 15) (i.val*original.indices 1+j.val)

def basis (original s : MachineState) : Matrix (Fin (original.indices 0)) (Fin (original.indices 1)) ℂ :=
  NLALocalIterationLowNumeratorPrologMeaning.basisArray (original.indices 0) (original.indices 1)
    (basisStar (original.indices 0) (original.indices 1) (original.indices 31)) s.memory

def coefficients (original s : MachineState) : Matrix (Fin (original.indices 1)) (Fin (original.indices 1)) ℂ :=
  fun k j=>star (readComplex s.memory
    (coefficientStar (original.indices 0) (original.indices 1) (original.indices 31)) (j.val*original.indices 1+k.val))

def flags (original s : MachineState) : Fin (original.indices 1) → ℝ :=
  fun k=>s.memory (NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31)+k.val)

structure Invariant (original : MachineState) (e : ℕ) (s : MachineState) : Prop where
  core : Core original e 0 s
  processed_le : e <= original.indices 1
  orthogonal : ∀ i j : Fin (original.indices 1),i≠j → columnPairing (basis original s) i j=0
  column_span : ∀ k : Fin (original.indices 1),(fun i=>basis original s i k)∈columnSpace (sourceMatrix original)
  flags_actual : ∀ k : Fin (original.indices 1),flags original s k=columnSquare (basis original s) k
  flags_window : ∀ k : Fin (original.indices 1),flags original s k=0 ∨
    ((64/81:ℝ) <= flags original s k ∧ flags original s k <= 1)
  future_basis : ∀ k : Fin (original.indices 1),e <= k.val → ∀ i : Fin (original.indices 0),basis original s i k=0
  future_coefficients : ∀ j : Fin (original.indices 1),e <= j.val → ∀ k : Fin (original.indices 1),coefficients original s k j=0
  past_future_coefficients : ∀ j : Fin (original.indices 1),j.val < e →
    ∀ k : Fin (original.indices 1),e <= k.val → coefficients original s k j=0
  reconstruction : ∀ j : Fin (original.indices 1),j.val < e →
    (fun i=>sourceMatrix original i j)=matApply (basis original s) (fun k=>coefficients original s k j)
  memory : ∀ a,a < original.indices 31 ∨ factorEnd original <= a → s.memory a=original.memory a
  indices : ∀ i,Outside i → s.indices i=original.indices i
  registers : ∀ i,83 <= i → s.registers i=original.registers i

end NLALocalIterationLowNumeratorGSData
end
