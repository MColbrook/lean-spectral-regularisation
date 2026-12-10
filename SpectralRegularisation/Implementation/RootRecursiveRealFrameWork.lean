module

public import SpectralRegularisation.Implementation.RootRecursiveFrameDataWork

@[expose] public section

/-! Two ordinary precision words are saved beside the sixteen natural words.
The return reader restores high real registers6000/6001 before the actual
natural-word pop, whose frame preserves them. These are finite RAM programs,
with every address increment, read and store charged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveFrames
open DeterministicSpectralRegularisation

def savePrecisionProgram : Program := [
  .indexLiteral 6 1 1,.write 5 250 2,.indexAdd 5 5 6 3,
  .write 5 251 4,.indexAdd 5 5 6 5,.halt]

def savePrecisionResult (s : MachineState) : MachineState :=
  {s with
    pc:=5,
    indices:=Function.update (Function.update s.indices 6 1) 5 (s.indices 5+2),
    memory:=Function.update (Function.update s.memory (s.indices 5) (s.registers 250)) (s.indices 5+1) (s.registers 251)}

def restorePrecisionProgram : Program := [
  .indexLiteral 6 1 1,.indexLiteral 7 2 2,.indexSub 5 5 7 3,.read 6000 5 4,
  .indexAdd 5 5 6 5,.read 6001 5 6,.indexSub 5 5 6 7,.halt]

def restorePrecisionResult (s : MachineState) : MachineState :=
  {s with
    pc:=7,
    indices:=Function.update (Function.update (Function.update s.indices 6 1) 7 2) 5 (s.indices 5-2),
    registers:=Function.update (Function.update s.registers 6000 (s.memory (s.indices 5-2))) 6001 (s.memory (s.indices 5-2+1))}

theorem precisionProgram_lengths : savePrecisionProgram.length=6 ∧ restorePrecisionProgram.length=8 := by decide

theorem savePrecision_execute (s : MachineState) (hpc : s.pc=0) :
    execute savePrecisionProgram 5 s=some (savePrecisionResult s) ∧
      Halted savePrecisionProgram (savePrecisionResult s) := by
  constructor
  · simp [execute,step,savePrecisionProgram,savePrecisionResult,hpc,Nat.add_assoc]
  · simp [Halted,savePrecisionProgram,savePrecisionResult]

theorem savePrecision_words (s : MachineState) :
    (savePrecisionResult s).memory (s.indices 5)=s.registers 250 ∧
      (savePrecisionResult s).memory (s.indices 5+1)=s.registers 251 ∧
      (savePrecisionResult s).indices 5=s.indices 5+2 := by
  simp [savePrecisionResult,show s.indices 5≠s.indices 5+1 by omega]

theorem savePrecision_frames (s : MachineState) :
    (∀ x,x < s.indices 5 ∨ s.indices 5+2 ≤ x → (savePrecisionResult s).memory x=s.memory x) ∧
      (∀ i,8 ≤ i → (savePrecisionResult s).indices i=s.indices i) ∧
      (savePrecisionResult s).registers=s.registers := by
  refine ⟨?_,?_,rfl⟩
  · intro x hx
    simp [savePrecisionResult,Function.update_of_ne (by omega : x≠s.indices 5),
      Function.update_of_ne (by omega : x≠s.indices 5+1)]
  · intro i hi
    simp [savePrecisionResult,Function.update_of_ne (by omega : i≠5),Function.update_of_ne (by omega : i≠6)]

theorem restorePrecision_execute (s : MachineState) (hpc : s.pc=0) :
    execute restorePrecisionProgram 7 s=some (restorePrecisionResult s) ∧
      Halted restorePrecisionProgram (restorePrecisionResult s) := by
  constructor
  · simp [execute,step,restorePrecisionProgram,restorePrecisionResult,hpc]
  · simp [Halted,restorePrecisionProgram,restorePrecisionResult]

theorem restorePrecision_values (s : MachineState) :
    (restorePrecisionResult s).indices 5=s.indices 5-2 ∧
      (restorePrecisionResult s).registers 6000=s.memory (s.indices 5-2) ∧
      (restorePrecisionResult s).registers 6001=s.memory (s.indices 5-2+1) := by
  simp [restorePrecisionResult]

theorem restorePrecision_frames (s : MachineState) :
    (restorePrecisionResult s).memory=s.memory ∧
      (∀ i,8 ≤ i → (restorePrecisionResult s).indices i=s.indices i) ∧
      (∀ i,6200 ≤ i → (restorePrecisionResult s).registers i=s.registers i) := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    simp [restorePrecisionResult,Function.update_of_ne (by omega : i≠5),
      Function.update_of_ne (by omega : i≠6),Function.update_of_ne (by omega : i≠7)]
  · intro i hi
    simp [restorePrecisionResult,Function.update_of_ne (by omega : i≠6000),Function.update_of_ne (by omega : i≠6001)]

theorem restore_saved_precision (base : ℕ) (eta accuracy : ℝ) (s : MachineState)
    (hTop : s.indices 5=base+18) (hEta : s.memory (base+16)=eta)
    (hAccuracy : s.memory (base+17)=accuracy) :
    (restorePrecisionResult s).indices 5=base+16 ∧
      (restorePrecisionResult s).registers 6000=eta ∧
      (restorePrecisionResult s).registers 6001=accuracy := by
  have hBase : s.indices 5-2=base+16 := by omega
  simpa [hBase,show base+16+1=base+17 by omega,hEta,hAccuracy] using restorePrecision_values s

end NLARootRecursiveFrames
end
