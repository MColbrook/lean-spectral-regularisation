module

public import SpectralRegularisation.Implementation.AdjugateVectorStageWork

@[expose] public section

noncomputable section
namespace NLAAdjugateVectorScalar
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateVectorProgram NLAAdjugateVectorCache NLAAdjugateVectorStage

theorem save_execute (s : MachineState) (hp : s.pc=address 2) :
 ∃ t,execute vectorProgram 2 s=some t ∧ t.pc=address 3 ∧
 t.memory=s.memory ∧ t.indices=s.indices ∧ t.registers 40=s.registers 0 ∧
 (∀ i,i≠40 → t.registers i=s.registers i) := by
 let u : MachineState:={s with registers:=Function.update s.registers 40 (s.registers 0),pc:=1}
 have he : execute saveProgram 1 {s with pc:=0}=some u := by simp [execute,step,saveProgram,u]
 have hh : Halted saveProgram u := by simp [Halted,saveProgram,u]
 refine ⟨callResult 2 3 u,?_,rfl,rfl,rfl,?_,?_⟩
 · simpa using execute_call 2 3 saveProgram (by decide) rfl s u hp 1 he hh
 · simp [callResult,relocateState,u]
 · intro i hi
   simp [callResult,relocateState,u,hi]

theorem restore_execute (s : MachineState) (hp : s.pc=address 9) :
 ∃ t,execute vectorProgram 2 s=some t ∧ Halted vectorProgram t ∧
 t.memory=s.memory ∧ t.indices=s.indices ∧ t.registers 0=s.registers 40 ∧
 (∀ i,i≠0 → t.registers i=s.registers i) := by
 let u : MachineState:={s with registers:=Function.update s.registers 0 (s.registers 40),pc:=1}
 have he : execute restoreProgram 1 {s with pc:=0}=some u := by simp [execute,step,restoreProgram,u]
 have hh : Halted restoreProgram u := by simp [Halted,restoreProgram,u]
 refine ⟨callResult 9 10 u,?_,program_halted _ rfl,rfl,rfl,?_,?_⟩
 · simpa using execute_call 9 10 restoreProgram (by decide) rfl s u hp 1 he hh
 · simp [callResult,relocateState,u]
 · intro i hi
   simp [callResult,relocateState,u,hi]

theorem guard_instruction : vectorProgram[address 3]?=
 some (.indexBranchLT 55000 55099 (address 8) (address 4)) := by
 rw [program_split 3 (by decide),←beforeBlocks_length 3 (by decide)]
 simp [block]

theorem branch_zero (output row col flag : ℕ) (s : MachineState)
 (hp : s.pc=address 3) (hc : Cached 0 output row col flag s) :
 execute vectorProgram 1 s=some {s with pc:=address 8} := by
 simp [execute,step,hp,guard_instruction,hc.order,hc.one]

theorem branch_positive (k output row col flag : ℕ) (s : MachineState)
 (hp : s.pc=address 3) (hc : Cached k output row col flag s) (hk : 0<k) :
 execute vectorProgram 1 s=some {s with pc:=address 4} := by
 have hn : ¬ k<1 := by omega
 simp [execute,step,hp,guard_instruction,hc.order,hc.one,hn]

end NLAAdjugateVectorScalar
end
