module

public import SpectralRegularisation.Implementation.RootAssemblyMiddleOutputContractsWork
public import SpectralRegularisation.Implementation.RootAssemblyThreeDecodedStagesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootDepthOne
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference NLARootDepthTwo
open scoped Matrix.Norms.L2Operator

/-- The interface returned by the ordinary depth-one subroutine suffices for the
original exact exponent. Its intermediate dimension and tolerance are checked by substitution. -/
theorem correct_from_middle_return {p:Parameters} {A:CMatrix p.n} {o:Output p.n} {d:ℕ} {B:CMatrix d} {ch:Output d}
    (depth:p.depth=0) (entry:StageEstimate p A o B ch) (child:MiddlePositive d B (p.delta/64) ch):
    CorrectOutput A p.delta threeStageConstant o:=by
  obtain ⟨q,dim,n,L,H,t,dp,dd,nd,stage,terminal⟩:=child
  subst d
  exact correct_from_decoded_stages p q A B H o ch t depth dp dd entry stage nd terminal
end NLARootDepthOne
end
