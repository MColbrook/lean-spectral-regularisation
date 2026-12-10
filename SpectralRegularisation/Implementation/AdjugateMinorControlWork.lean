module

public import SpectralRegularisation.Implementation.AdjugateMinorCacheWork

@[expose] public section

noncomputable section
namespace NLAAdjugateMinorControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAAdjugateMinorProgram NLAAdjugateMinorCache NLAAdjugateMinorAlgebra

def mappedState (s : MachineState) (deletedRow row : ℕ) : MachineState :=
 {s with pc:=address 5,indices:=Function.update s.indices 52007 (skipIndex deletedRow row)}

theorem map_guard : batchProgram[address 2]?=
 some (.indexBranchLT 52006 52004 (address 3) (address 4)) := by
 rw [program_split 2 (by decide),←beforeBlocks_length 2 (by decide)]
 simp [block]

theorem low_map : batchProgram[address 3]?=
 some (.indexAdd 52007 52006 52098 (address 5)) := by
 rw [program_split 3 (by decide),←beforeBlocks_length 3 (by decide)]
 simp [block]

theorem high_map : batchProgram[address 4]?=
 some (.indexAdd 52007 52006 52099 (address 5)) := by
 rw [program_split 4 (by decide),←beforeBlocks_length 4 (by decide)]
 simp [block]

theorem map_execute (k source output deletedRow deletedCol row : ℕ) (s : MachineState)
 (hp : s.pc=address 2) (h : Cached k source output deletedRow deletedCol row s) :
 execute batchProgram 2 s=some (mappedState s deletedRow row) := by
 by_cases hm : row<deletedRow
 · simp [execute,step,hp,map_guard,low_map,h.counter,h.deletedRow,h.zero,hm,mappedState,skipIndex]
 · simp [execute,step,hp,map_guard,high_map,h.counter,h.deletedRow,h.one,hm,mappedState,skipIndex]

theorem mapped_cached (k source output deletedRow deletedCol row : ℕ) (s : MachineState)
 (h : Cached k source output deletedRow deletedCol row s) :
 Cached k source output deletedRow deletedCol row (mappedState s deletedRow row) := by
 constructor <;> simp [mappedState,h.order,h.minorOrder,h.sourceBase,h.outputBase,
  h.deletedRow,h.deletedCol,h.counter,h.zero,h.one,h.two]

theorem prefix_cached (k source output deletedRow deletedCol row : ℕ) (s : MachineState)
 (h : Cached k source output deletedRow deletedCol row s) :
 Cached k source output deletedRow deletedCol row (run prefixAssignments s) := by
 constructor <;> simp [prefixAssignments,run,applyAssignment,destination,value,
  h.order,h.minorOrder,h.sourceBase,h.outputBase,h.deletedRow,h.deletedCol,h.counter,h.zero,h.one,h.two]

theorem suffix_cached (k source output deletedRow deletedCol row : ℕ) (s : MachineState)
 (h : Cached k source output deletedRow deletedCol row s) :
 Cached k source output deletedRow deletedCol row (run suffixAssignments s) := by
 constructor <;> simp [suffixAssignments,run,applyAssignment,destination,value,
  h.order,h.minorOrder,h.sourceBase,h.outputBase,h.deletedRow,h.deletedCol,h.counter,h.zero,h.one,h.two]

theorem setup_execute (k source output deletedRow deletedCol : ℕ) (s : MachineState)
 (hp : s.pc=0) (h0 : s.indices 0=k) (h1 : s.indices 1=deletedRow)
 (h2 : s.indices 2=deletedCol) (h15 : s.indices 15=source) (h16 : s.indices 16=output) :
 ∃ t,execute batchProgram 11 s=some t ∧ t.pc=address 1 ∧
 Cached k source output deletedRow deletedCol 0 t ∧ t.memory=s.memory ∧
 t.registers=s.registers ∧ (∀ i,52100 ≤ i → t.indices i=s.indices i) := by
 let initial : MachineState:={s with pc:=0}
 let u:=run setupAssignments initial
 obtain ⟨he,hh,_⟩:=program_correct setupAssignments initial rfl
 have hStart : s.pc=address 0 := by simpa [address] using hp
 have hExec:=execute_call 0 1 (program setupAssignments) (by decide) rfl s u hStart
  setupAssignments.length he hh
 refine ⟨callResult 0 1 u,by simpa [setupAssignments] using hExec,rfl,?_,?_,?_,?_⟩
 · exact cached_transfer k source output deletedRow deletedCol 0 u _
    (setup_cached k source output deletedRow deletedCol initial h0 h1 h2 h15 h16)
    (fun _ _=>rfl)
 · exact run_memory setupAssignments initial
 · exact run_reals setupAssignments initial
 · intro i hi
   exact assignments_high setupAssignments (Or.inl rfl) initial i hi

end NLAAdjugateMinorControl
end
