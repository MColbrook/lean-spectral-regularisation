module

public import SpectralRegularisation.Implementation.RootFactorFrameMetadataWork
public import SpectralRegularisation.Implementation.RootChildNormalizationWork
public import SpectralRegularisation.Implementation.RootFactorSavedWordsWork

@[expose] public section

/-! Fixed parent-frame and both-factor normalization sequence. Both normalized
factor arrays precede one reusable child arena. Even the cluster case may
normalize the inner factor without recursing on it; all charged work is kept.
The original centre is already stored in the parent frame before these calls.
Actual ordinary execution and the two child calls are separate obligations. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFactorNormalization
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def innerAssignments : List Assignment := [
  .literal 33514 0,.add 0 32009 33514,.add 15 32040 33514,.add 17 5 33514]

def middleAssignments : List Assignment := [
  .literal 33514 0,.add 33511 15 33514,.sub 0 33300 32009,.add 15 32041 33514]

def finishAssignments : List Assignment := [
  .literal 33514 0,.add 33512 15 33514,.add 33513 17 33514]

def sources (radix : ℕ) : List Program := [NLARootFactorFrame.frameProgram,program innerAssignments,
  NLARootChildNormalization.normalizationProgram radix,program middleAssignments,
  NLARootChildNormalization.normalizationProgram radix,program finishAssignments,
  NLARootFactorFrameWords.storePairProgram 8 33511 33512]

def size (radix : ℕ) : ℕ := 2*(NLARootChildNormalization.normalizationProgram radix).length+103

def normalizationProgram (radix : ℕ) : Program := chainCode (sources radix) 0 (size radix)++[.halt]

def clock (radix m k : ℕ) : ℕ :=
  NLARootCirclePreparationExecution.preparationClock radix k+
    NLARootCirclePreparationExecution.preparationClock radix (m-k)+139

theorem source_size (radix : ℕ) : ((sources radix).map List.length).sum=size radix := by
  simp [sources,size,program_length,innerAssignments,middleAssignments,finishAssignments,
    NLARootFactorFrame.frame_length,NLARootFactorFrameWords.storePair_length]
  omega

theorem program_length (radix : ℕ) : (normalizationProgram radix).length=
    2*(NLARootChildNormalization.normalizationProgram radix).length+104 := by
  rw [normalizationProgram,List.length_append,chainCode_length,source_size]
  simp [size]

theorem program_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=size radix) :
    Halted (normalizationProgram radix) s := by
  have h:=instruction_at_prefix (chainCode (sources radix) 0 (size radix)) [] .halt
  rw [chainCode_length,source_size] at h
  simpa only [Halted,normalizationProgram,hpc] using h

theorem inner_values (k Fo : ℕ) (s : MachineState)
    (hK : s.indices 32009=k) (hFo : s.indices 32040=Fo) :
    (run innerAssignments s).indices 0=k ∧ (run innerAssignments s).indices 15=Fo ∧
      (run innerAssignments s).indices 17=s.indices 5 ∧ (run innerAssignments s).indices 5=s.indices 5 := by
  simp [innerAssignments,run,applyAssignment,value,destination,hK,hFo]

theorem middle_values (m k Go inner : ℕ) (s : MachineState)
    (hM : s.indices 33300=m) (hK : s.indices 32009=k) (hGo : s.indices 32041=Go)
    (hInner : s.indices 15=inner) :
    (run middleAssignments s).indices 33511=inner ∧ (run middleAssignments s).indices 0=m-k ∧
      (run middleAssignments s).indices 15=Go ∧ (run middleAssignments s).indices 17=s.indices 17 ∧
      (run middleAssignments s).indices 5=s.indices 5 := by
  simp [middleAssignments,run,applyAssignment,value,destination,hM,hK,hGo,hInner]

theorem finish_values (s : MachineState) :
    (run finishAssignments s).indices 33512=s.indices 15 ∧
      (run finishAssignments s).indices 33513=s.indices 17 ∧
      (run finishAssignments s).indices 33511=s.indices 33511 ∧
      (run finishAssignments s).indices 5=s.indices 5 := by
  simp [finishAssignments,run,applyAssignment,value,destination]

theorem assignment_frame (args : List Assignment)
    (hArgs : args=innerAssignments ∨ args=middleAssignments ∨ args=finishAssignments)
    (s : MachineState) (i : ℕ) (hi : 3610 ≤ i) (hOut : i∉[33514,33511,33512,33513]) :
    (run args s).indices i=s.indices i := by
  apply run_index_outside
  rcases hArgs with rfl|rfl|rfl <;> simp [innerAssignments,middleAssignments,finishAssignments,destination]
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hOut;omega

end NLARootFactorNormalization
end
