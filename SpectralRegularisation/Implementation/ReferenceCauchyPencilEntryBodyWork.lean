module

public import SpectralRegularisation.Implementation.ReferenceCauchyPencilEntryProgramWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! Actual eighteen-instruction scatter body. The source vector is physically read; I-S is
formed from the computed diagonal bit. -/
noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilEntry
open DeterministicSpectralRegularisation NLAPolynomialDegree

def entrySourceAddress (s : MachineState) : ℕ :=
  s.indices 43010*s.indices 43009+s.indices 43004

def entryTargetAddress (s : MachineState) : ℕ :=
  ((s.indices 43010*s.indices 43001+s.indices 43002)*s.indices 43001+s.indices 43003)*
    s.indices 43009+s.indices 43005

def sourceLoaded (s : MachineState) : MachineState :=
  { s with
    pc:=17
    indices:=Function.update (Function.update s.indices 43011 (entrySourceAddress s))
      43012 (entrySourceAddress s+s.indices 43008)
    registers:=Function.update (Function.update s.registers 8 (s.memory (entrySourceAddress s)))
      9 (s.memory (entrySourceAddress s+s.indices 43008)) }

def entrySubtracted (s : MachineState) : MachineState :=
  { sourceLoaded s with
    pc:=19
    registers:=Function.update (Function.update (sourceLoaded s).registers
      8 (s.registers 2-s.memory (entrySourceAddress s)))
      9 (s.registers 0-s.memory (entrySourceAddress s+s.indices 43008)) }

def targetReady (s : MachineState) : MachineState :=
  { entrySubtracted s with
    pc:=26
    indices:=Function.update (Function.update (sourceLoaded s).indices 43013 (entryTargetAddress s))
      43014 (entryTargetAddress s+s.indices 43008) }

def entryStored (s : MachineState) : MachineState :=
  { targetReady s with
    pc:=28
    memory:=Function.update (Function.update s.memory (entryTargetAddress s)
      (s.registers 2-s.memory (entrySourceAddress s)))
      (entryTargetAddress s+s.indices 43008)
      (s.registers 0-s.memory (entrySourceAddress s+s.indices 43008)) }

def entryAdvanced (s : MachineState) : MachineState :=
  { entryStored s with
    pc:=11
    indices:=Function.update (targetReady s).indices 43010 (s.indices 43010+s.indices 43008) }

theorem sourceLoaded_execute (s : MachineState) (hp : s.pc=12) :
    execute entryProgram 5 s=some (sourceLoaded s) := by
  simp [execute,step,entryProgram,hp,sourceLoaded,entrySourceAddress]

theorem entrySubtracted_execute (s : MachineState) :
    execute entryProgram 2 (sourceLoaded s)=some (entrySubtracted s) := by
  simp [execute,step,entryProgram,entrySubtracted,sourceLoaded]

theorem targetReady_execute (s : MachineState) :
    execute entryProgram 7 (entrySubtracted s)=some (targetReady s) := by
  simp [execute,step,entryProgram,targetReady,entrySubtracted,sourceLoaded,entryTargetAddress,entrySourceAddress]

theorem entryStored_execute (s : MachineState) :
    execute entryProgram 2 (targetReady s)=some (entryStored s) := by
  simp [execute,step,entryProgram,entryStored,targetReady,entrySubtracted,sourceLoaded]

theorem entryAdvanced_execute (s : MachineState) :
    execute entryProgram 2 (entryStored s)=some (entryAdvanced s) := by
  simp [execute,step,entryProgram,entryAdvanced,entryStored,targetReady,entrySubtracted,sourceLoaded]

theorem entryBody_execute (s : MachineState) (hp : s.pc=12) :
    execute entryProgram 18 s=some (entryAdvanced s) := by
  rw [show 18=5+(2+(7+(2+2))) from rfl,execute_add,sourceLoaded_execute s hp,Option.bind_some,
    execute_add,entrySubtracted_execute s,Option.bind_some,execute_add,targetReady_execute s,Option.bind_some,
    execute_add,entryStored_execute s,Option.bind_some]
  exact entryAdvanced_execute s

theorem entryBody_value (s : MachineState) (hOne : s.indices 43008=1) (hTwo : s.indices 43009=2)
    (hZero : s.registers 0=0) :
    readComplex (entryAdvanced s).memory (entryTargetAddress s) 0=
      (⟨s.registers 2,0⟩:ℂ)-readComplex s.memory (s.indices 43004) (s.indices 43010) := by
  have hSource : entrySourceAddress s=s.indices 43004+2*s.indices 43010 := by
    simp only [entrySourceAddress,hTwo];ring
  apply Complex.ext <;>
    simp [entryAdvanced,entryStored,readComplex,hOne,hZero,hSource]

theorem entryBody_memory_frame (s : MachineState) (address : ℕ)
    (hR : address≠entryTargetAddress s) (hI : address≠entryTargetAddress s+s.indices 43008) :
    (entryAdvanced s).memory address=s.memory address := by
  simp [entryAdvanced,entryStored,hR,hI]

theorem entryBody_keeps_inputs (s : MachineState) (r : ℕ) (hr : r<43010) :
    (entryAdvanced s).indices r=s.indices r := by
  simp [entryAdvanced,entryStored,targetReady,entrySubtracted,sourceLoaded,
    show r≠43010 by omega,show r≠43011 by omega,show r≠43012 by omega,
    show r≠43013 by omega,show r≠43014 by omega]

theorem entryBody_counter (s : MachineState) :
    (entryAdvanced s).indices 43010=s.indices 43010+s.indices 43008 := by simp [entryAdvanced]

theorem entryBody_keeps_low_reals (s : MachineState) (r : ℕ) (hr : r<8) :
    (entryAdvanced s).registers r=s.registers r := by
  simp [entryAdvanced,entryStored,targetReady,entrySubtracted,sourceLoaded,
    show r≠8 by omega,show r≠9 by omega]

end NLAReferenceCauchyPencilEntry
