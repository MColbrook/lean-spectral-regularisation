module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGatherExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorDotExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorSumExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorUnaryCallsWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorResidualCallsWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorTraceAppendWork

@[expose] public section

/-! Constructed seven-stage output witnesses for one actual projection
and residual pass. These witnesses are outputs of executed kernels; the
raw factor is never given a successful child execution as an input. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorPrologData
open DeterministicSpectralRegularisation
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorLayout

def Stages (original : MachineState) (j q : ℕ) (initial final : MachineState) : Prop :=
  ∃ gathered dotted scaled adjointed summed subtracted : MachineState,
    NLALocalIterationLowNumeratorGatherExecution.Result original j q initial gathered ∧
    NLALocalIterationLowNumeratorDotExecution.Result original j q gathered dotted ∧
    NLALocalIterationLowNumeratorUnaryCalls.ScaleResult original j q dotted scaled ∧
    NLALocalIterationLowNumeratorUnaryCalls.AdjointResult original j q scaled adjointed ∧
    NLALocalIterationLowNumeratorSumExecution.Result original j q adjointed summed ∧
    NLALocalIterationLowNumeratorResidualCalls.SubtractResult original j q summed subtracted ∧
    NLALocalIterationLowNumeratorResidualCalls.SquareResult original j q subtracted final

structure Result (original : MachineState) (j q : ℕ) (initial final : MachineState) : Prop extends Core original j q final where
  stages : Stages original j q initial final
  memory : ∀ a,a < NLALocalIterationLowNumeratorLayout.input (original.indices 0) (original.indices 1) (original.indices 31) ∨
    NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)+2*original.indices 0 <= a →
      final.memory a=initial.memory a
  indices : ∀ i,Outside i → final.indices i=initial.indices i
  registers : ∀ i,83 <= i → final.registers i=initial.registers i

theorem result_output_pc {original initial final : MachineState} {j q : ℕ}
    (h : Result original j q initial final) (pc : ℕ) : Result original j q initial {final with pc:=pc} := by
  refine ⟨h.toCore.output_pc pc,?_,h.memory,h.indices,h.registers⟩
  rcases h.stages with ⟨g,d,s,a,u,v,hG,hD,hS,hA,hU,hV,hZ⟩
  exact ⟨g,d,s,a,u,v,hG,hD,hS,hA,hU,hV,⟨hZ.toCore.output_pc pc,hZ.value,hZ.memory,hZ.indices,hZ.registers⟩⟩

theorem prolog_blocks (d r F : ℕ) :
    NLALocalIterationLowNumeratorLayout.input d r F+2*d <= NLALocalIterationLowNumeratorLayout.projection d r F ∧
    NLALocalIterationLowNumeratorLayout.projection d r F+2*r <= transposeBuffer d r F ∧
    transposeBuffer d r F+2*r <= basisPlain d r F ∧
    basisPlain d r F+2*(r*d) <= sumVector d r F ∧
    sumVector d r F+2*d <= NLALocalIterationLowNumeratorLayout.residual d r F := by
  refine ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,?_,Nat.le_refl _⟩
  unfold sumVector
  rw [Nat.mul_comm r d]

end NLALocalIterationLowNumeratorPrologData
end
