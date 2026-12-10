module

/- Ordinary read-only scan for L[k]>=psi*U[k-1], g<=k<=h. Fixed16
   instructions, no root/log/floor operation. This file proves local steps. -/
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusGapScanMachine
open DeterministicSpectralRegularisation

def gapProgram : Program := [
  .indexLiteral 6 1 1,.indexLiteral 7 0 2,.indexAdd 4 1 7 3,
  .indexAdd 8 2 6 4,.indexLiteral 3 0 5,
  .indexBranchLT 4 8 6 15,
  .indexSub 19 4 6 7,.indexAdd 18 16 19 8,.read 0 18 9,
  .indexAdd 18 15 4 10,.read 1 18 11,.mul 2 0 5 12,
  .branchLT 1 2 13 14,.indexAdd 4 4 6 5,.indexLiteral 3 1 15,.halt]

def setupState (s : MachineState) : MachineState :=
  let f := Function.update s.indices 6 1
  let f := Function.update f 7 0
  let f := Function.update f 4 (s.indices 1)
  let f := Function.update f 8 (s.indices 2+1)
  {s with pc:=5,indices:=Function.update f 3 0}

def loadedState (s : MachineState) : MachineState :=
  let f := Function.update s.indices 19 (s.indices 4-1)
  let f := Function.update f 18 (s.indices 16+(s.indices 4-1))
  let f := Function.update f 18 (s.indices 15+s.indices 4)
  let R := Function.update s.registers 0 (s.memory (s.indices 16+(s.indices 4-1)))
  let R := Function.update R 1 (s.memory (s.indices 15+s.indices 4))
  {s with
    pc:=12
    indices:=f
    registers:=Function.update R 2 (s.memory (s.indices 16+(s.indices 4-1))*s.registers 5)}

def skipState (s : MachineState) : MachineState :=
  {loadedState s with pc:=5,indices:=Function.update (loadedState s).indices 4 (s.indices 4+1)}

def foundState (s : MachineState) : MachineState :=
  {loadedState s with pc:=15,indices:=Function.update (loadedState s).indices 3 1}

def exhaustedState (s : MachineState) : MachineState := {s with pc:=15}

theorem gapProgram_length : gapProgram.length=16 := by decide

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute gapProgram 5 s=some (setupState s) := by
  simp [execute,step,gapProgram,setupState,hpc]

theorem load_execute (s : MachineState) (hpc : s.pc=5) (hk : s.indices 4<s.indices 8)
    (hOne : s.indices 6=1) : execute gapProgram 7 s=some (loadedState s) := by
  simp [execute,step,gapProgram,loadedState,hpc,hk,hOne]

theorem skip_execute (s : MachineState) (hpc : s.pc=5) (hk : s.indices 4<s.indices 8)
    (hOne : s.indices 6=1)
    (hFail : s.memory (s.indices 15+s.indices 4)<s.memory (s.indices 16+(s.indices 4-1))*s.registers 5) :
    execute gapProgram 9 s=some (skipState s) := by
  simp [execute,step,gapProgram,loadedState,skipState,hpc,hk,hOne,hFail]

theorem found_execute (s : MachineState) (hpc : s.pc=5) (hk : s.indices 4<s.indices 8)
    (hOne : s.indices 6=1)
    (hGap : s.memory (s.indices 16+(s.indices 4-1))*s.registers 5≤s.memory (s.indices 15+s.indices 4)) :
    execute gapProgram 9 s=some (foundState s) := by
  simp [execute,step,gapProgram,loadedState,foundState,hpc,hk,hOne,not_lt.mpr hGap]

theorem exhausted_execute (s : MachineState) (hpc : s.pc=5) (hk : s.indices 8≤s.indices 4) :
    execute gapProgram 1 s=some (exhaustedState s) := by
  simp [execute,step,gapProgram,exhaustedState,hpc,not_lt.mpr hk]

theorem gap_halted (s : MachineState) (hpc : s.pc=15) : Halted gapProgram s := by
  simp [Halted,gapProgram,hpc]

theorem setup_values (s : MachineState) :
    (setupState s).indices 4=s.indices 1 ∧ (setupState s).indices 8=s.indices 2+1 ∧
      (setupState s).indices 6=1 ∧ (setupState s).indices 3=0 := by
  simp [setupState]

theorem loaded_values (s : MachineState) :
    (loadedState s).registers 0=s.memory (s.indices 16+(s.indices 4-1)) ∧
      (loadedState s).registers 1=s.memory (s.indices 15+s.indices 4) ∧
      (loadedState s).registers 2=s.memory (s.indices 16+(s.indices 4-1))*s.registers 5 := by
  simp [loadedState]

theorem states_memory (s : MachineState) :
    (setupState s).memory=s.memory ∧ (loadedState s).memory=s.memory ∧
      (skipState s).memory=s.memory ∧ (foundState s).memory=s.memory ∧ (exhaustedState s).memory=s.memory := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem states_indices (s : MachineState) (i : ℕ)
    (h3 : i≠3) (h4 : i≠4) (h6 : i≠6) (h7 : i≠7) (h8 : i≠8) (h18 : i≠18) (h19 : i≠19) :
    (setupState s).indices i=s.indices i ∧ (loadedState s).indices i=s.indices i ∧
      (skipState s).indices i=s.indices i ∧ (foundState s).indices i=s.indices i ∧
      (exhaustedState s).indices i=s.indices i := by
  simp [setupState,loadedState,skipState,foundState,exhaustedState,
    Function.update_of_ne,h3,h4,h6,h7,h8,h18,h19]

theorem states_registers (s : MachineState) (i : ℕ) (hi : 3 ≤ i) :
    (setupState s).registers i=s.registers i ∧ (loadedState s).registers i=s.registers i ∧
      (skipState s).registers i=s.registers i ∧ (foundState s).registers i=s.registers i ∧
      (exhaustedState s).registers i=s.registers i := by
  have h0 : i≠0 := by omega
  have h1 : i≠1 := by omega
  have h2 : i≠2 := by omega
  simp [setupState,loadedState,skipState,foundState,exhaustedState,Function.update_of_ne,h0,h1,h2]

end NLAAnnulusGapScanMachine
end
