module

public import SpectralRegularisation.Implementation.UniformMatrixSchedulerWork

@[expose] public section

/-! An opaque endpoint for the checked charged-chain compiler, proved with
the program list abstract. Concrete clients supply actual stage executions;
this is a compiler lemma and not an execution oracle for a main theorem. -/
noncomputable section
set_option autoImplicit false
namespace NLARootChargedChainEndpoint
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

theorem chain_executes (kernels : List Program) (target : ℕ) (hne : kernels ≠ [])
    (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (hTrace : ChainExecution kernels initial ticks final) :
    execute (chainCode kernels 0 target ++ [.halt]) ticks initial=some {final with pc:=target} := by
  have h := chainExecution_compile hTrace [] [.halt] target
  have hInit : {initial with pc:=0}=initial := by rw [←hp]
  simpa only [List.nil_append,List.length_nil,hInit,ite_eq_right hne] using h

end NLARootChargedChainEndpoint
end
