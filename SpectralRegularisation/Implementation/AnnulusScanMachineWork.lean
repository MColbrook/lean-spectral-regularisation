module

/- A fixed ordinary two-pointer annulus search. Memory is read-only.
   Inputs: index0=m,15=Lbase,16=Ubase; real0=eta,5=psi.
   Loop head9; halt21; outputs index1=interior count,4=annulus index,
   real0/1=inner/outer radius. No floor, logarithm or root opcode. -/
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

noncomputable section
namespace NLAAnnulusScanMachine
open DeterministicSpectralRegularisation

def scanProgram : Program := [
  .indexLiteral 2 0 1,
  .indexLiteral 3 1 2,
  .indexLiteral 1 0 3,
  .indexLiteral 4 0 4,
  .literal 6 2 5,
  .mul 0 0 6 6,
  .mul 1 0 5 7,
  .mul 2 5 5 8,
  .mul 2 2 5 9,
  .indexBranchLT 1 0 10 21,
  .indexAdd 18 16 1 11,
  .read 3 18 12,
  .branchLT 3 0 13 14,
  .indexAdd 1 1 3 9,
  .indexAdd 18 15 1 15,
  .read 4 18 16,
  .branchLT 1 4 21 17,
  .indexAdd 1 1 3 18,
  .indexAdd 4 4 3 19,
  .mul 0 0 2 20,
  .mul 1 1 2 9,
  .halt]

def setupState (s : MachineState) : MachineState :=
  {s with
    pc := 9
    indices := Function.update (Function.update (Function.update (Function.update s.indices 2 0) 3 1) 1 0) 4 0
    registers := Function.update (Function.update (Function.update (Function.update s.registers 6 2)
      0 (s.registers 0*2)) 1 (s.registers 0*2*s.registers 5)) 2 ((s.registers 5*s.registers 5)*s.registers 5)}

def loadedUpper (s : MachineState) : MachineState :=
  {s with
    pc := 12
    indices := Function.update s.indices 18 (s.indices 16+s.indices 1)
    registers := Function.update s.registers 3 (s.memory (s.indices 16+s.indices 1))}

def skipState (s : MachineState) : MachineState :=
  {loadedUpper s with pc := 9, indices := Function.update (loadedUpper s).indices 1 (s.indices 1+1)}

def loadedPair (s : MachineState) : MachineState :=
  {loadedUpper s with
    pc := 16
    indices := Function.update (loadedUpper s).indices 18 (s.indices 15+s.indices 1)
    registers := Function.update (loadedUpper s).registers 4 (s.memory (s.indices 15+s.indices 1))}

def hitState (s : MachineState) : MachineState :=
  {loadedPair s with
    pc := 9
    indices := Function.update (Function.update (loadedPair s).indices 1 (s.indices 1+1)) 4 (s.indices 4+1)
    registers := Function.update (Function.update (loadedPair s).registers 0 (s.registers 0*s.registers 2))
      1 (s.registers 1*s.registers 2)}

def exitState (s : MachineState) : MachineState := {loadedPair s with pc:=21}
def exhaustedState (s : MachineState) : MachineState := {s with pc:=21}

theorem scanProgram_length : scanProgram.length=22 := by decide

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute scanProgram 9 s=some (setupState s) := by
  simp [execute,step,scanProgram,hpc,setupState]

theorem skip_execute (s : MachineState) (hpc : s.pc=9) (hi : s.indices 1<s.indices 0)
    (hone : s.indices 3=1) (h : s.memory (s.indices 16+s.indices 1)<s.registers 0) :
    execute scanProgram 5 s=some (skipState s) := by
  simp [execute,step,scanProgram,hpc,hi,hone,h,skipState,loadedUpper]

theorem hit_execute (s : MachineState) (hpc : s.pc=9) (hi : s.indices 1<s.indices 0)
    (hone : s.indices 3=1) (hU : s.registers 0 ≤ s.memory (s.indices 16+s.indices 1))
    (hL : s.memory (s.indices 15+s.indices 1) ≤ s.registers 1) :
    execute scanProgram 11 s=some (hitState s) := by
  simp [execute,step,scanProgram,hpc,hi,hone,not_lt.mpr hU,not_lt.mpr hL,hitState,loadedPair,loadedUpper]

theorem exit_execute (s : MachineState) (hpc : s.pc=9) (hi : s.indices 1<s.indices 0)
    (hU : s.registers 0 ≤ s.memory (s.indices 16+s.indices 1))
    (hL : s.registers 1<s.memory (s.indices 15+s.indices 1)) :
    execute scanProgram 7 s=some (exitState s) := by
  simp [execute,step,scanProgram,hpc,hi,not_lt.mpr hU,hL,exitState,loadedPair,loadedUpper]

theorem exhausted_execute (s : MachineState) (hpc : s.pc=9) (hi : s.indices 0 ≤ s.indices 1) :
    execute scanProgram 1 s=some (exhaustedState s) := by
  simp [execute,step,scanProgram,hpc,not_lt.mpr hi,exhaustedState]

theorem halted (s : MachineState) (hpc : s.pc=21) : Halted scanProgram s := by
  simp [Halted,scanProgram,hpc]

theorem state_memory (s : MachineState) :
    (setupState s).memory=s.memory ∧ (skipState s).memory=s.memory ∧
    (hitState s).memory=s.memory ∧ (exitState s).memory=s.memory ∧
    (exhaustedState s).memory=s.memory := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem state_frames (s : MachineState) :
    (∀ r, 19 ≤ r →
      (setupState s).indices r=s.indices r ∧ (skipState s).indices r=s.indices r ∧
      (hitState s).indices r=s.indices r ∧ (exitState s).indices r=s.indices r ∧
      (exhaustedState s).indices r=s.indices r) ∧
    (∀ r, 7 ≤ r →
      (setupState s).registers r=s.registers r ∧ (skipState s).registers r=s.registers r ∧
      (hitState s).registers r=s.registers r ∧ (exitState s).registers r=s.registers r ∧
      (exhaustedState s).registers r=s.registers r) := by
  constructor
  · intro r hr
    simp [setupState,skipState,hitState,exitState,exhaustedState,loadedPair,loadedUpper,
      Function.update_of_ne (by omega : r≠1),Function.update_of_ne (by omega : r≠2),
      Function.update_of_ne (by omega : r≠3),Function.update_of_ne (by omega : r≠4),
      Function.update_of_ne (by omega : r≠18)]
  · intro r hr
    simp [setupState,skipState,hitState,exitState,exhaustedState,loadedPair,loadedUpper,
      Function.update_of_ne (by omega : r≠0),Function.update_of_ne (by omega : r≠1),
      Function.update_of_ne (by omega : r≠2),Function.update_of_ne (by omega : r≠3),
      Function.update_of_ne (by omega : r≠4),Function.update_of_ne (by omega : r≠6)]

end NLAAnnulusScanMachine
end
