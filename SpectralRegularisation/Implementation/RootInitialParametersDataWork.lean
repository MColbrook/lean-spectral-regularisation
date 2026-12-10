module

public import SpectralRegularisation.Implementation.RootLiteralInitialReferenceWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialDataWork

@[expose] public section

/-! Literal approved initial parameter words and largest-radius predicate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialParameters
open DeterministicSpectralRegularisation NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

def Words (n : ℕ) (delta : ℝ) (s : MachineState) (p : Parameters) : Prop :=
  p.n=n ∧ p.depth=0 ∧ p.L=s.indices 91010 ∧ p.delta=delta ∧
  p.radius=s.registers 106180 ∧ s.indices 0=n ∧ s.registers 90000=delta ∧
  s.indices 107700=paperM n 0 ∧ s.indices 107710=paperK n

def Largest (p : Parameters) : Prop :=
  ∀ j : ℤ,((2:ℝ)^j)^2 ≤ p.delta^2*(paperM p.n p.depth:ℝ)/
    ((2:ℝ)^40*(p.n:ℝ)^2*(p.L:ℝ)) → (2:ℝ)^j ≤ p.radius

end NLARootInitialParameters
end
