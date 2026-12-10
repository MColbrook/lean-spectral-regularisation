module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSDataWork

@[expose] public section

/-! Exact finite mathematical outcomes to be derived from the actual GS
body. These are local semantic summaries, never raw factor input oracles. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorGSOutcomeData
open DeterministicSpectralRegularisation NLALocalIterationLowNumeratorGSData
open NLALocalIterationLowNumeratorFactorization

def sourceVector (original : MachineState) (j : Fin (original.indices 1)) : Fin (original.indices 0) → ℂ :=
  fun i=>sourceMatrix original i j

def projectedCoefficients (original initial : MachineState) (j : Fin (original.indices 1)) : Fin (original.indices 1) → ℂ :=
  projectionCoefficients (basis original initial) (sourceVector original j)

def residualVector (original initial : MachineState) (j : Fin (original.indices 1)) : Fin (original.indices 0) → ℂ :=
  orthogonalResidual (basis original initial) (sourceVector original j)

def normalizedVector (original initial : MachineState) (j : Fin (original.indices 1)) (delta : ℝ) : Fin (original.indices 0) → ℂ :=
  fun i=>residualVector original initial j i/(delta:ℂ)

structure ZeroCase (original initial final : MachineState) (j : Fin (original.indices 1)) : Prop where
  residual_zero : residualVector original initial j=0
  basis_same : basis original final=basis original initial
  coefficient_update : coefficients original final=Matrix.updateCol (coefficients original initial) j (projectedCoefficients original initial j)
  flags_same : flags original final=flags original initial

structure PositiveCase (original initial final : MachineState) (j : Fin (original.indices 1)) (delta : ℝ) : Prop where
  positive : 0 < delta
  basis_update : basis original final=Matrix.updateCol (basis original initial) j (normalizedVector original initial j delta)
  coefficient_update : coefficients original final=Matrix.updateCol (coefficients original initial) j
    (Function.update (projectedCoefficients original initial j) j (delta:ℂ))
  flag_actual : flags original final j=columnSquare (basis original final) j
  flag_window : (64/81:ℝ) <= flags original final j ∧ flags original final j <= 1
  other_flags : ∀ k : Fin (original.indices 1),k≠j → flags original final k=flags original initial k

def Outcome (original initial final : MachineState) (j : Fin (original.indices 1)) : Prop :=
  ZeroCase original initial final j ∨ ∃ delta : ℝ,PositiveCase original initial final j delta

end NLALocalIterationLowNumeratorGSOutcomeData
end
