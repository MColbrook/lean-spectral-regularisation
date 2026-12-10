module

public import SpectralRegularisation.Implementation.ComplexSelectionMemoryWork

@[expose] public section

/-! Actual fourteen-op real-to-complex packing and its charged setup/body. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualRealComplexPack
open DeterministicSpectralRegularisation NLAComplexSelectionMemory

def packProgram : Program := [
  .indexLiteral 110310 0 1,
  .indexLiteral 110311 1 2,
  .indexAdd 110313 110301 110310 3,
  .indexAdd 110314 110302 110310 4,
  .literal 1 0 5,
  .indexBranchLT 110310 110300 6 13,
  .read 0 110313 7,
  .indexAdd 110313 110313 110311 8,
  .write 110314 0 9,
  .indexAdd 110314 110314 110311 10,
  .write 110314 1 11,
  .indexAdd 110314 110314 110311 12,
  .indexAdd 110310 110310 110311 5,
  .halt]


def ready (s : MachineState) : MachineState :=
  {s with
    pc:=5
    indices:=Function.update (Function.update (Function.update (Function.update s.indices
      110310 0) 110311 1) 110313 (s.indices 110301)) 110314 (s.indices 110302)
    registers:=Function.update s.registers 1 0}

def bodyResult (s : MachineState) : MachineState :=
  {s with
    pc:=5
    indices:=Function.update (Function.update (Function.update s.indices
      110313 (s.indices 110313+1)) 110314 (s.indices 110314+2)) 110310 (s.indices 110310+1)
    registers:=Function.update s.registers 0 (s.memory (s.indices 110313))
    memory:=putWord s.memory (s.indices 110314) 0 (s.memory (s.indices 110313):ℂ)}

theorem packProgram_length : packProgram.length=14 := by rfl

theorem setup_correct (s : MachineState) (hp : s.pc=0) :
    execute packProgram 5 s=some (ready s) := by
  simp [execute,step,packProgram,hp,ready]

theorem body_correct (s : MachineState) (hp : s.pc=6)
    (hOne : s.indices 110311=1) (hZero : s.registers 1=0) :
    execute packProgram 7 s=some (bodyResult s) := by
  simp [execute,step,packProgram,hp,hOne,hZero,bodyResult,putWord,Nat.add_assoc]

theorem body_values (s : MachineState) :
    (bodyResult s).pc=5 ∧ (bodyResult s).indices 110310=s.indices 110310+1 ∧
      (bodyResult s).indices 110311=s.indices 110311 ∧
      (bodyResult s).indices 110313=s.indices 110313+1 ∧
      (bodyResult s).indices 110314=s.indices 110314+2 ∧
      (bodyResult s).registers 1=s.registers 1 := by
  simp [bodyResult]

theorem ready_frames (s : MachineState) :
    (∀ i,i≠110310 → i≠110311 → i≠110313 → i≠110314 → (ready s).indices i=s.indices i) ∧
      (∀ r,2 ≤ r → (ready s).registers r=s.registers r) := by
  constructor
  · intro i h0 h1 h2 h3
    simp [ready,h0,h1,h2,h3]
  · intro r hr
    simp [ready,show r≠1 by omega]

theorem body_frames (s : MachineState) :
    (∀ i,i≠110310 → i≠110311 → i≠110313 → i≠110314 → (bodyResult s).indices i=s.indices i) ∧
      (∀ r,2 ≤ r → (bodyResult s).registers r=s.registers r) := by
  constructor
  · intro i h0 h1 h2 h3
    simp [bodyResult,h0,h2,h3]
  · intro r hr
    simp [bodyResult,show r≠0 by omega]

end NLAIndividualRealComplexPack
end
