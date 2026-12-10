module

public import SpectralRegularisation.Implementation.RealMergeRootWork
public import SpectralRegularisation.Implementation.RealMergePassSetupWork

@[expose] public section

/-! One fixed42-entry pass: clipped argument preparation, ordinary-array
merge, and an executed offset update. Length, width and array bases are
ordinary cached words5000..3; no input-sized code or sorted-list opcode. -/
noncomputable section
set_option autoImplicit false
namespace NLARealMergePassProgram
open DeterministicSpectralRegularisation NLARealMergeMachine NLARealMergePassSetup

def header : Program := [
  .indexLiteral 5004 0 1,
  .indexBranchLT 5004 5000 2 41]

def argsCode : Program := chunkArgsProgram.map
  (relocateInstruction 2 (.copy 0 0 17))

def mergeCode : Program := mergeProgram.map
  (relocateInstruction 17 (.indexAdd 5004 5013 5012 1))

def passProgram : Program := header++argsCode++mergeCode++[.halt]

theorem header_length : header.length=2 := rfl
theorem argsCode_length : argsCode.length=15 := rfl
theorem mergeCode_length : mergeCode.length=24 := rfl
theorem passProgram_length : passProgram.length=42 := rfl

theorem args_embed : passProgram=
    embedProgram header chunkArgsProgram (mergeCode++[.halt]) (.copy 0 0 17) := by
  simp [passProgram,argsCode,header_length,embedProgram,List.append_assoc]

theorem merge_embed : passProgram=
    embedProgram (header++argsCode) mergeProgram [.halt] (.indexAdd 5004 5013 5012 1) := by
  simp [passProgram,mergeCode,header_length,argsCode_length,embedProgram,List.append_assoc]

theorem pass_enter (s : MachineState) (hpc : s.pc=0) :
    execute passProgram 1 s=some {s with pc:=1,indices:=Function.update s.indices 5004 0} := by
  simp [execute,step,passProgram,header,hpc]

theorem pass_guard_true (s : MachineState) (hpc : s.pc=1)
    (h : s.indices 5004 < s.indices 5000) :
    execute passProgram 1 s=some {s with pc:=2} := by
  simp [execute,step,passProgram,header,hpc,h]

theorem pass_guard_false (s : MachineState) (hpc : s.pc=1)
    (h : ¬s.indices 5004 < s.indices 5000) :
    execute passProgram 1 s=some {s with pc:=41} := by
  simp [execute,step,passProgram,header,hpc,h]

theorem pass_halted (s : MachineState) (hpc : s.pc=41) : Halted passProgram s := by
  simp [Halted,passProgram,header,argsCode,mergeCode,chunkArgsProgram,mergeProgram,hpc]

theorem args_in_pass (s : MachineState) (hpc : s.pc=2) :
    execute passProgram 13 s=some {readyState s with pc:=17} := by
  let initial : MachineState:={s with pc:=0}
  have he:=chunkArgs_execute initial rfl
  have hh:=chunkArgs_halted initial
  have hStart : relocateState header.length initial=s := by
    change {s with pc:=2+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute header chunkArgsProgram (mergeCode++[.halt])
    (.copy 0 0 17) 12 initial (readyState initial) he
  rw [←args_embed,hStart] at hTrace
  have hFetch:=embedProgram_halt_target header chunkArgsProgram (mergeCode++[.halt])
    (.copy 0 0 17) (readyState initial) hh
  rw [←args_embed] at hFetch
  have hReturn : execute passProgram 1 (relocateState header.length (readyState initial))=
      some {readyState s with pc:=17} := by
    simp only [execute,step,hFetch,Option.bind_some]
    simp [relocateState,readyState,initial]
  change execute passProgram (12+1) s=_
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem pass_keeps_parameter (i : ℕ) (hi : 5000 ≤ i ∧ i ≤ 5003) :
    programKeepsIndex passProgram i := by
  rcases hi with ⟨hLow,hHigh⟩
  interval_cases i <;> unfold programKeepsIndex <;> decide

end NLARealMergePassProgram
end
