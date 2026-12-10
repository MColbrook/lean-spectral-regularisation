module

public import SpectralRegularisation.Implementation.RootAssemblyDecodedStageEstimateWork
public import SpectralRegularisation.Implementation.RootAssemblyPositiveTerminalQuantitiesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootDepthOne
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference NLARootDepthTwo
open scoped Matrix.Norms.L2Operator

/-- At a positive retained return the stage output and the actual smaller
terminal response share their matrix, tolerance, and decoded eigenbasis. -/
def MiddlePositive (n:ℕ) (A:CMatrix n) (δ:ℝ) (o:Output n):Prop :=
  ∃ (p:Parameters) (dim:p.n=n) (d L:ℕ) (H:CMatrix d) (ch:Output d),
    p.depth=1 ∧ p.delta=δ ∧ 0<d ∧ StageEstimate p (cast (congrArg CMatrix dim.symm) A)
      (cast (congrArg Output dim.symm) o) H ch ∧ Quantities H (p.delta/64) ch L

def MiddleEmpty (n:ℕ) (A:CMatrix n) (δ:ℝ) (o:Output n):Prop:=
  ∃ p:Parameters,p.n=n ∧ p.depth=1 ∧ p.delta=δ ∧ accelerated p ∧ CorrectOutput A δ ((2:ℝ)^100) o ∧
    projectorMass o≤8*Q p*Real.sqrt n ∧ inverseGap A o≤Q p

end NLARootDepthOne
end
