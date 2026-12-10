module

public import SpectralRegularisation.Implementation.RootAssemblyPositiveTerminalChildWork
public import SpectralRegularisation.Implementation.RootAssemblyLiteralCorrectedPrivateEntryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootDepthTwo
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootGeneralGenerator
  NLAExternalUniformMatrixBackend NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator

/-- Select the verified uniform matrix backend and fixed rank scheme once,
before any order, matrix or tolerance is supplied. Thus the positive-order
terminal solver itself has no backend or adoption assumption. -/
theorem exists_positive_terminal_solver :
    ∃ (q R:ℕ) (be:UniformBackend) (C:ℝ) (code:Program) (K D:ℝ),0<K ∧ 0<D ∧
    ∀ (d:ℕ) (A:CMatrix d) (δ:ℝ),0<d → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (ticks:ℕ) (f:MachineState),execute code ticks (initialState d A δ)=some f ∧ Halted code f ∧
      Paid q R be C K D d δ ticks ∧ ChildOutput A δ (decodeOutput d f.memory) ∧ Post d A δ (decodeOutput d f.memory):=by
  obtain ⟨q,R,sch,C,hq,_,_,_,adopt⟩:=uniform_retained_adoption
  obtain ⟨be⟩:=exists_uniform_backend_below_238
  obtain ⟨code,K,D,hK,hD,all⟩:=positive_terminal_child sch hq be adopt
  exact ⟨q,R,be,C,code,K,D,hK,hD,all⟩
end NLARootDepthTwo
end
