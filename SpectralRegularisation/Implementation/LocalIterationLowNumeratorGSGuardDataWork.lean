module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSBodyProgramWork

@[expose] public section

/-! Actual residual flag and real zero guard. A zero source is identified
by an executed sum of squared words; no inverse or external norm is used. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorGSGuardData
open DeterministicSpectralRegularisation NLALocalIterationLowNumeratorCore
open NLALocalIterationLowNumeratorGSBodyProgram

def zeroReady (s : MachineState) : MachineState := {s with pc:=1,registers:=Function.update s.registers 82 0}

def Chosen (original : MachineState) (j q : ℕ) (initial final : MachineState) : Prop :=
  (NLAVectorSquaredSumProgram.value (original.indices 0) 1
      (NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)) initial.memory=0 ∧
    final={initial with pc:=choiceSize}) ∨
  NLALocalIterationLowNumeratorPositiveUpdateExecution.Result original j q initial final

theorem zero_correct (s : MachineState) (hp : s.pc=0) :
    execute zeroProgram 1 s=some (zeroReady s) ∧ Halted zeroProgram (zeroReady s) := by
  constructor
  · simp [execute,step,zeroProgram,zeroReady,hp]
  · simp [Halted,zeroProgram,zeroReady]

theorem zero_core {original s : MachineState} {j q : ℕ} (h : Core original j q s) : Core original j q (zeroReady s) :=
  h.transfer (fun _ _=>rfl)

theorem value_nonnegative (count source : ℕ) (memory : ℕ → ℝ) :
    0 <= NLAVectorSquaredSumProgram.value count 1 source memory := by
  unfold NLAVectorSquaredSumProgram.value
  apply Finset.sum_nonneg
  intro k hk
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem current_square {original initial final : MachineState} {j q : ℕ}
    (h : NLALocalIterationLowNumeratorPrologData.Result original j q initial final) :
    final.registers 64=NLAVectorSquaredSumProgram.value (original.indices 0) 1
      (NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)) final.memory := by
  rcases h.stages with ⟨g,d,s,a,u,v,hG,hD,hS,hA,hU,hV,hZ⟩
  simpa only [hZ.memory] using hZ.value

theorem positive_input_pc {original initial final : MachineState} {j q : ℕ}
    (h : NLALocalIterationLowNumeratorPositiveUpdateExecution.Result original j q {initial with pc:=0} final) :
    NLALocalIterationLowNumeratorPositiveUpdateExecution.Result original j q initial final := by
  refine ⟨h.core,?_⟩
  rcases h.stages with ⟨n,hn,hc⟩
  exact ⟨n,by exact {hn with},hc⟩

end NLALocalIterationLowNumeratorGSGuardData
end
