module

public import SpectralRegularisation.Implementation.FastL1RecordMergeRootWork
public import SpectralRegularisation.Implementation.FastL1RecordMergePassSetupWork

@[expose] public section

/-! One fixed42-entry pass: clipped argument preparation, ordinary-array
merge, and an executed offset update. Length, width and array bases are
ordinary cached words5000..3; no input-sized code or sorted-list opcode. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergePassProgram
open DeterministicSpectralRegularisation NLAFastL1RecordMergeMachine NLAFastL1RecordMergePassSetup

def header : Program := [
  .indexLiteral 114354 0 1,
  .indexBranchLT 114354 114350 2 67]

def argsCode : Program := chunkArgsProgram.map
  (relocateInstruction 2 (.copy 0 0 20))

def mergeCode : Program := mergeProgram.map
  (relocateInstruction 20 (.indexAdd 114354 114363 114362 1))

def passProgram : Program := header++argsCode++mergeCode++[.halt]

theorem header_length : header.length=2 := rfl
theorem argsCode_length : argsCode.length=18 := rfl
theorem mergeCode_length : mergeCode.length=47 := rfl
theorem passProgram_length : passProgram.length=68 := rfl

theorem args_embed : passProgram=
    embedProgram header chunkArgsProgram (mergeCode++[.halt]) (.copy 0 0 20) := by
  simp [passProgram,argsCode,header_length,embedProgram,List.append_assoc]

theorem merge_embed : passProgram=
    embedProgram (header++argsCode) mergeProgram [.halt] (.indexAdd 114354 114363 114362 1) := by
  simp [passProgram,mergeCode,header_length,argsCode_length,embedProgram,List.append_assoc]

theorem pass_enter (s : MachineState) (hpc : s.pc=0) :
    execute passProgram 1 s=some {s with pc:=1,indices:=Function.update s.indices 114354 0} := by
  simp [execute,step,passProgram,header,hpc]

theorem pass_guard_true (s : MachineState) (hpc : s.pc=1)
    (h : s.indices 114354 < s.indices 114350) :
    execute passProgram 1 s=some {s with pc:=2} := by
  simp [execute,step,passProgram,header,hpc,h]

theorem pass_guard_false (s : MachineState) (hpc : s.pc=1)
    (h : ¬s.indices 114354 < s.indices 114350) :
    execute passProgram 1 s=some {s with pc:=67} := by
  simp [execute,step,passProgram,header,hpc,h]

theorem pass_halted (s : MachineState) (hpc : s.pc=67) : Halted passProgram s := by
  simp [Halted,passProgram,header,argsCode,mergeCode,chunkArgsProgram,mergeProgram,hpc]

theorem args_in_pass (s : MachineState) (hpc : s.pc=2) :
    execute passProgram 16 s=some {readyState s with pc:=20} := by
  let initial : MachineState:={s with pc:=0}
  have he:=chunkArgs_execute initial rfl
  have hh:=chunkArgs_halted initial
  have hStart : relocateState header.length initial=s := by
    change {s with pc:=2+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute header chunkArgsProgram (mergeCode++[.halt])
    (.copy 0 0 20) 15 initial (readyState initial) he
  rw [←args_embed,hStart] at hTrace
  have hFetch:=embedProgram_halt_target header chunkArgsProgram (mergeCode++[.halt])
    (.copy 0 0 20) (readyState initial) hh
  rw [←args_embed] at hFetch
  have hReturn : execute passProgram 1 (relocateState header.length (readyState initial))=
      some {readyState s with pc:=20} := by
    simp only [execute,step,hFetch,Option.bind_some]
    simp [relocateState,readyState,initial]
  change execute passProgram (15+1) s=_
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem pass_keeps_parameter (i : ℕ) (hi : 114350 ≤ i ∧ i ≤ 114353) :
    programKeepsIndex passProgram i := by
  rcases hi with ⟨hLow,hHigh⟩
  interval_cases i <;> unfold programKeepsIndex <;> decide

end NLAFastL1RecordMergePassProgram
end
