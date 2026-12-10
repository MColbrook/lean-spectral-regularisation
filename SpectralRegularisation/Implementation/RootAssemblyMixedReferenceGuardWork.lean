module

public import SpectralRegularisation.Implementation.RootBatchControlledIterationsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MixedReference
open DeterministicSpectralRegularisation

/-- Word 114016 is the normal selector word (0 retained, 1 individual,
2 batch). The frozen early-return adapter writes 3 after its separate test. -/
def finish (body : Program) := 4+body.length
def header (body : Program) : Program :=
  [.indexLiteral 180200 1 1,.indexLiteral 180201 3 2,
   .indexBranchLT 114016 180200 (finish body) 3,.indexBranchLT 114016 180201 4 (finish body)]
def code (body : Program) : Program := embedProgram (header body) body [.halt] (.indexBranchLT 0 0 0 0)
def frame (s : MachineState) (pc : ℕ) : MachineState :=
  {s with pc:=pc,indices:=Function.update (Function.update s.indices 180200 1) 180201 3}

theorem exit_halts (body : Program) (s : MachineState) : Halted (code body) (frame s (finish body)) := by
  have length : (header body++body.map (relocateInstruction (header body).length (.indexBranchLT 0 0 0 0))).length=finish body := by
    simp [header,finish];omega
  have h := instruction_at_prefix (header body++body.map (relocateInstruction (header body).length (.indexBranchLT 0 0 0 0))) [] .halt
  rw [length] at h
  simpa only [Halted,code,embedProgram,List.append_assoc,frame] using h

theorem stopped_guard (body : Program) (s : MachineState) (stop : s.indices 114016=0 ∨ 3≤s.indices 114016) :
    ∃ t, t≤4 ∧ execute (code body) t {s with pc:=0}=some (frame s (finish body)) ∧
      Halted (code body) (frame s (finish body)) := by
  rcases stop with zero|finished
  · exact ⟨3,by decide,by simp [execute,step,code,header,embedProgram,frame,zero],exit_halts body s⟩
  · have first : ¬s.indices 114016<1 := by omega
    have next : ¬s.indices 114016<3 := by omega
    exact ⟨4,by decide,by simp [execute,step,code,header,embedProgram,frame,first,next],exit_halts body s⟩

theorem positive_round {body : Program} {s f : MachineState} {ticks : ℕ}
    (go : s.indices 114016=1 ∨ s.indices 114016=2)
    (run : execute body ticks (frame s 0)=some f) (halt : Halted body f) :
    execute (code body) (4+ticks+1) {s with pc:=0}=some {f with pc:=0} := by
  have first : ¬s.indices 114016<1 := by omega
  have next : s.indices 114016<3 := by omega
  have entry : execute (code body) 4 {s with pc:=0}=some (frame s 4) := by
    simp [execute,step,code,header,embedProgram,frame,first,next]
  have e := embedProgram_execute (header body) body [.halt] (.indexBranchLT 0 0 0 0) ticks (frame s 0) f run
  change execute (code body) ticks (frame s 4)=some (relocateState 4 f) at e
  have h := embedProgram_halt_target (header body) body [.halt] (.indexBranchLT 0 0 0 0) f halt
  change (code body)[4+f.pc]?=some (.indexBranchLT 0 0 0 0) at h
  rw [execute_add,execute_add,entry,Option.bind_some,e,Option.bind_some]
  simp [execute,step,relocateState,h]
end NLARootBatch.MixedReference
end
