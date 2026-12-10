module

public import SpectralRegularisation.Implementation.RootFFTOverlapProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootFFTOverlapDecoder
open DeterministicSpectralRegularisation

def selected (s : MachineState) : MachineState :=
  {s with
    pc:=5
    indices:=Function.update s.indices 65013
      (if s.indices 65010 < s.indices 65012 then 0 else s.indices 65000-s.indices 65010)}

def addressed (s : MachineState) : MachineState :=
  let i:=Function.update s.indices 65014 (s.indices 65013*s.indices 65015)
  let i:=Function.update i 16 (i 65002+i 65014)
  let i:=Function.update i 65014 (i 65010*i 65016)
  let i:=Function.update i 17 (i 65003+i 65014)
  let i:=Function.update i 0 (i 65016+i 65017)
  {s with pc:=10,indices:=i}

def prepared (s : MachineState) : MachineState := addressed (selected s)

def incremented (s : MachineState) : MachineState :=
  {s with
    pc:=0
    indices:=Function.update s.indices 65010 (s.indices 65010+s.indices 65012)}

theorem select_execute (s : MachineState) (hp : s.pc=1) :
    execute loopProgram (if s.indices 65010 < s.indices 65012 then 3 else 2) s=
      some (selected s) := by
  by_cases h : s.indices 65010 < s.indices 65012 <;>
    simp [execute,step,loopProgram,loopBefore,embedProgram,selected,hp,h]

theorem address_execute (s : MachineState) (hp : s.pc=5) :
    execute loopProgram 5 s=some (addressed s) := by
  simp [execute,step,loopProgram,loopBefore,embedProgram,addressed,hp]

theorem prefix_execute (s : MachineState) (hp : s.pc=0)
    (ha : s.indices 65010 < s.indices 65011) :
    execute loopProgram (if s.indices 65010 < s.indices 65012 then 9 else 8) s=
      some (prepared s) := by
  have hf : execute loopProgram 1 s=some {s with pc:=1} := by
    simp [execute,step,loopProgram,loopBefore,embedProgram,hp,ha]
  by_cases h : s.indices 65010 < s.indices 65012
  · have he : execute loopProgram 3 {s with pc:=1}=some (selected s) := by
      simpa [h,selected] using select_execute {s with pc:=1} rfl
    rw [if_pos h,show 9=1+(3+5) by decide,execute_add,hf,Option.bind_some,
      execute_add,he,Option.bind_some]
    exact address_execute _ rfl
  · have he : execute loopProgram 2 {s with pc:=1}=some (selected s) := by
      simpa [h,selected] using select_execute {s with pc:=1} rfl
    rw [if_neg h,show 8=1+(2+5) by decide,execute_add,hf,Option.bind_some,
      execute_add,he,Option.bind_some]
    exact address_execute _ rfl

theorem loop_stop_execute (s : MachineState)
    (hs : loopProgram[s.pc]?=some (.indexAdd 65010 65010 65012 0)) :
    execute loopProgram 1 s=some (incremented s) := by
  simp [execute,step,hs,incremented]

theorem loop_finish_execute (s : MachineState) (hp : s.pc=0)
    (he : s.indices 65011 ≤ s.indices 65010) :
    execute loopProgram 1 s=some {s with pc:=37} ∧
      Halted loopProgram {s with pc:=37} := by
  constructor
  · simp [execute,step,loopProgram,loopBefore,embedProgram,hp,Nat.not_lt.mpr he]
  · exact loop_halt

theorem prepared_memory (s : MachineState) : (prepared s).memory=s.memory := rfl
theorem prepared_registers (s : MachineState) : (prepared s).registers=s.registers := rfl
theorem incremented_memory (s : MachineState) : (incremented s).memory=s.memory := rfl
theorem incremented_registers (s : MachineState) : (incremented s).registers=s.registers := rfl

end NLARootFFTOverlapDecoder
end
