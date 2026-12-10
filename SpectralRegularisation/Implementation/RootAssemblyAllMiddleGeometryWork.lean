module

public import SpectralRegularisation.Implementation.RootAssemblyOrdinaryMiddleCompletionWork
public import SpectralRegularisation.Implementation.RootAssemblyEarlyTerminalGeometryWork
public import SpectralRegularisation.Implementation.RootAssemblyScalarMiddleGeometryWork
public import SpectralRegularisation.Implementation.RootAssemblyTopEmptyMiddleWork
public import SpectralRegularisation.Implementation.RootAssemblyTopReturnedCertificateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootDepthOne
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference NLARootDepthTwo
open scoped Matrix.Norms.L2Operator

def MiddleAnswer (n:ℕ) (A:CMatrix n) (δ:ℝ) (o:Output n):Prop :=
  (n<2^20 → Post n A δ o) ∧ (2^20≤n → LargeAnswer n A δ o)

/-- Every actual middle return, across both size regimes and both retained
cases, supplies exactly the bounds for the original conditioning inequality. -/
theorem correct_from_middle_answer {p:Parameters} {A:CMatrix p.n} {o:Output p.n} {d:ℕ} {B:CMatrix d} {ch:Output d}
    (depth:p.depth=0) (entry:StageEstimate p A o B ch) (positive:0<d)
    (system:ChildOutput B (p.delta/64) ch) (child:MiddleAnswer d B (p.delta/64) ch):
    CorrectOutput A p.delta threeStageConstant o:=by
  by_cases small:d<2^20
  · have post:=child.1 small
    by_cases scalar:d=1
    · subst d
      exact correct_from_scalar_middle p A o B ch depth entry system post
    · have ord:2≤d:=by omega
      obtain ⟨ok,L,quant⟩:=post.2 ord
      exact correct_from_early_terminal depth entry ord small ok quant
  · rcases child.2 (Nat.le_of_not_gt small) with empty|retained
    · exact correct_from_middle_empty depth entry empty
    · exact correct_from_middle_return depth entry retained

end NLARootDepthOne
end
